import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.is-attribute'],
	description: "The key of an element whose is attribute is the empty String is its local name: a defined custom element gets the value through its setter (client only: custom element registry)",
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync, logs }) {
		assert.deepEqual(target.firstElementChild.calls, [['foo', 'a']]);
	}
});
