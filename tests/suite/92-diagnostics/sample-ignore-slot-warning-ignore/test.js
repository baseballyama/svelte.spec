import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'Stacked svelte-ignore comments suppress both codes of a slotted element (ported from validator/slot-warning-ignore)',
	kind: 'compile',
	warnings: []
});
