import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.modifier.invalid"],
	description: "A style: directive with two modifiers is style_directive_invalid_modifier, even if both are important",
	kind: 'compile-error',
	error: { code: 'style_directive_invalid_modifier' }
});
