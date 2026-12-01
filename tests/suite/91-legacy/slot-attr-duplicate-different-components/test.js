import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate'],
	description: 'The same slot name may be used by children of different component elements',
	kind: 'runtime',
	html: '<p slot="a">x</p><p slot="a">y</p>'
});
