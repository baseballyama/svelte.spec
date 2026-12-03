import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'Stacked svelte-ignore comments before a slotted element, one with an unrelated code (ported from validator/slot-warning2)',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events']
});
