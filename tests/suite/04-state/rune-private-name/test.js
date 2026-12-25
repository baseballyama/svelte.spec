import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.rune.invalid-name'],
	description: 'A private name after a rune name does not name a rune',
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
