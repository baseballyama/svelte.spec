import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax", "decl.syntax.not-declaration"],
	description: "Declaration tags with several declarators, patterns, no initializer and a semicolon are accepted; {letter} and {type = 1} are expression tags",
	kind: "compile",
	warnings: []
});
