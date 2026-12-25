import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.rune.invalid-usage', 'state.rune.shadowed'],
	description: 'In legacy mode, a variable initialized with a call of a parameter named $state is not an invalid use of the rune',
	kind: 'compile',
	warnings: []
});
