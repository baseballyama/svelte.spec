import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.derived'],
	description: 'state_unsafe_mutation is thrown to the reader of the derived, in development mode too (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['state_unsafe_mutation']);
	}
});
