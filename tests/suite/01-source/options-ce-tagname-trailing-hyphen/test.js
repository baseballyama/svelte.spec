import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "A tag name ending with the hyphen is valid",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
