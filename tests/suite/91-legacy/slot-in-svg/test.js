import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default'],
	description: 'Slot content passed into an SVG context is created in the SVG namespace',
	kind: 'runtime',
	html: '<svg><g><rect width="1" height="1"></rect></g></svg>',
	test({ target, assert }) {
		assert.equal(target.querySelector('rect').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
