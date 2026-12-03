import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.unsafe-mutation.effect-ok'],
	description:
		'Writing a state variable and a state proxy property from code that runs outside every reaction (a microtask callback, and an exported function called by the test), while a derived exists, does not throw state_unsafe_mutation (the server runs no microtask before rendering)',
	kind: 'runtime',
	html: '<p>0 0 0</p>',

	async test({ target, assert, flushSync, instance }) {
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>10 20 10</p>');
		instance.bump();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>11 22 11</p>');
	}
});
