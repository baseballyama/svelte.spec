import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.early.placement'],
	description: 'A let: directive is only allowed on components, elements, slot elements and svelte:fragment',
	kind: 'compile-error',
	error: { code: 'let_directive_invalid_placement' }
});
