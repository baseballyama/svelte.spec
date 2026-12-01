import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "Without as, a parenthesised expression directly after the collection is part of the collection expression (a call)",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
