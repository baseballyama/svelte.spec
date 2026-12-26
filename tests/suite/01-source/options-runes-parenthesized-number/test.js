import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.element.boolean'],
	description: 'A literal in parentheses is checked as the literal: (1) is not a Boolean',
	kind: 'compile-error',
	error: { code: 'svelte_options_invalid_attribute_value' }
});
