import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Reading a prop in a closure, a $derived or a fallback does not warn',
	kind: 'compile',
	warnings: []
});
