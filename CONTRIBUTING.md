# Contribution guidelines

Please check with the repository owner before creating any pull requests. Not
all changes will be accepted, so it's best to discuss before doing any work.

## Code conventions

When defining a `class` for a set of "axioms", follow these guidelines:

1. All `Type` parameters must be `outParam` by default: e.g.
   `{ℤ : outParam Type}`. This makes the (valid for this project) assumption
   that any code which uses this class will only find one possible `Type` for
   each parameter.
1. No instance parameters should be `outParam`.
1. When referencing prerequisite classes in instance parameters, use the
   most general class available, e.g. `Addition ℚ` not `Addition.Ops ℚ`.
1. In some cases, the main `Type` parameter for the class may prevent some type
   errors by being a `semiOutParam` instead; this seems to happen for `Ops`
   classes where coercions can't be applied to uses of the operator when
   `outParam` is used.
