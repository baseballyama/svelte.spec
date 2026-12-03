import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'A regular element with an is attribute is a custom element owner: a slot attribute nested in it is accepted (only attribute_avoid_is is reported; near miss: slot-attr-early-placement-is-absent without the is attribute is rejected)',
	kind: 'compile-warning',
	warnings: ['attribute_avoid_is']
});
