import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.is-attribute"],
	description: "An element with an is attribute is treated as a custom element: an object value is assigned as a property, whereas an ordinary div gets an attribute (client only)",
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, flushSync, logs, target, mode }) {
		const [custom, plain] = target.querySelectorAll('div');
		assert.deepEqual(custom.obj, { a: 1 });
		assert.equal(custom.hasAttribute('obj'), false);
		assert.equal(plain.getAttribute('obj'), '[object Object]');
	}
});
