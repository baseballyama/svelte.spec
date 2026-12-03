import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'svelte-ignore before a slotted element in component children applies to that element only for the listed code (ported from validator/slot-warning)',
	kind: 'compile-warning',
	warnings: ['a11y_click_events_have_key_events']
});
