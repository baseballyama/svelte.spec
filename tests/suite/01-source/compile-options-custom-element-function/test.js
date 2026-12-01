import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.missing-custom-element"],
	description: "A customElement function returning true counts as the customElement option (near miss)",
	kind: 'compile',
	compileOptions: { customElement: () => true },
	warnings: []
});
