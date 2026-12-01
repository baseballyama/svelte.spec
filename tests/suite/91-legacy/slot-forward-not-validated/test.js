import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.slot-element'],
	description: 'The slot attribute of a slot element is not subject to the slot attribute early errors (placement, duplicates, non-text value)',
	kind: 'compile',
	warnings: []
});
