import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props","options.ce.valid-object"],
	description: "Each accepted type name",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
