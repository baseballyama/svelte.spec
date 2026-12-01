import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.missing-custom-element", "options.ce.null"],
	description: "customElement={null} also warns without the customElement compile option",
	kind: 'compile-warning',
	warnings: ["options_missing_custom_element"]
});
