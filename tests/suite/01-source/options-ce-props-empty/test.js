import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.props","options.ce.valid-object"],
	description: "An empty customElement props object is accepted",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
