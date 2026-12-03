import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "A tag name with an astral code point is valid",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
