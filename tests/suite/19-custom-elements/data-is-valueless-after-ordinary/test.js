import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.undefined-object', 'ce.data.is-attribute'],
	description: "An object is assigned as a property of an element whose is attribute has no value, whose local name is not the name of a defined custom element, also when a number was applied to an ordinary element with the same name before (client only: the server serializes attributes)",
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		const el = target.querySelectorAll('section')[1];
		assert.equal(typeof el.foo, 'object');
		assert.equal(el.hasAttribute('foo'), false);
	}
});
