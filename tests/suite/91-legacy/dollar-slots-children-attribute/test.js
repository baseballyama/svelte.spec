import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slots-object.children-attribute'],
	description: 'A children attribute makes $$slots.default true, but the slot element still renders its fallback content',
	kind: 'runtime',
	html: '<p>{"default":true}</p>fallback'
});
