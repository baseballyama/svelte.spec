import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax.not-declaration","decl.invalid-type"],
	description: "Expressions that start with the identifier type (member access, calls, tagged templates, relational operators, comments) are expression tags (ported from validator/declaration-tag-invalid-type-2)",
	kind: 'compile',
});
