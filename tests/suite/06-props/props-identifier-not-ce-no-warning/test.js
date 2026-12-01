import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.custom-element'],
	description: 'A rest property outside custom elements does not warn',
	kind: 'compile',
	warnings: []
});
