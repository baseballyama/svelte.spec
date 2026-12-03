import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.null"],
	description: "customElement=\"{null}\" is an expression tag whose expression is null",
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
