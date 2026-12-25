import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter'],
	description: 'A defined custom element inside `foreignObject` receives an attribute value through its property setter, like one in HTML content (client only: the server has no registry)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target }) {
		const el = target.querySelector('setter-in-foreign');
		assert.deepEqual(el.received, { a: 1 });
		assert.equal(Object.hasOwn(el, 'data'), false);
	}
});
