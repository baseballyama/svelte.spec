import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.missing-custom-element"],
	description: "A customElement function returning false: the warning is emitted",
	kind: 'compile-warning',
	compileOptions: { customElement: () => false },
	warnings: ["options_missing_custom_element"]
});
