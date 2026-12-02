import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate', 'legacy.slot-attr.early.placement'],
	description: 'Children of a custom element may share a slot attribute value (ported from compiler-errors/component-slot-duplicate-error)',
	kind: 'runtime',
	html: '<c-e><c-e-item slot="allowed"></c-e-item><c-e-item slot="allowed"></c-e-item></c-e>'
});
