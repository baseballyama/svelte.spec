import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.modifier.invalid"],
	description: "A style: directive with a modifier other than important is style_directive_invalid_modifier",
	kind: 'compile-error',
	error: { code: 'style_directive_invalid_modifier' }
});
