import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.shadow","options.ce.valid-object"],
	description: "shadow: \"none\" is accepted",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
