import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.tagname"],
	description: "A tag name with non-ASCII PCENChar code points is valid (near miss)",
	kind: 'compile',
	compileOptions: {"customElement":true},
	warnings: []
});
