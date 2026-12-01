import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.scope.not-components'],
	description: 'Attributes of svelte:component and legacy slot elements are not checked',
	kind: 'compile',
	warnings: []
});
