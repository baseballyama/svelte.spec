import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.update', 'ce.data.undefined-primitive'],
	description: 'Ported from custom-elements-samples/late-ce-mount: an element rendered before its class is defined, and one created after, both receive a later object value through the setter of the class (client only)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target, flushSync }) {
		const [first] = target.querySelectorAll('ce-t-defined-later');
		assert.equal(first.hasAttribute('property'), false);
		target.querySelector('button').click();
		flushSync();
		const all = target.querySelectorAll('ce-t-defined-later');
		assert.equal(all.length, 2);
		assert.equal(all[0].textContent, 'object|{"foo":"bar"}');
		assert.equal(all[1].textContent, 'object|{"foo":"bar"}');
	}
});
