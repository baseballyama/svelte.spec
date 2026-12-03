import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.object-shape","options.ce.valid-object"],
	description: "A method with an identifier key is accepted (near miss)",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
