import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.undefined-object', 'ce.data.undefined-primitive'],
	description: 'On a custom element that is not defined, a function value is not assigned as a property but set as an attribute converted to a String (client only: the server serializes attributes)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target, instance }) {
		const el = target.querySelector('ce-t-data-undefined-function');
		assert.equal(el.getAttribute('fn'), String(instance.fn));
		assert.equal(Object.hasOwn(el, 'fn'), false);
		assert.equal(el.fn, undefined);
	}
});
