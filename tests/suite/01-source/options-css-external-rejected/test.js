import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.css-value"],
	description: "css=\"external\" is not accepted in svelte:options (only \"injected\")",
	kind: 'compile-error',
	error: { code: "svelte_options_invalid_attribute_value" }
});
