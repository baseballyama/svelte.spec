import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate'],
	description: 'Text that consists only of form feeds is white space text next to an element with slot="default"',
	kind: 'compile'
});
