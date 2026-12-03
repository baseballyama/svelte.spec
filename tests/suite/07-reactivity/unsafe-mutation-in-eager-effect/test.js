import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.eager'],
	description: 'A write made by the callback of $inspect(...).with (an eager effect) throws state_unsafe_mutation, although the callback runs untracked; the error propagates out of the write that ran the eager effect (development mode, where $inspect is active) (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs.length, 3);
		assert.equal(logs[0], 'init 0');
		assert.equal(logs[1], 'update 1');
		assert.match(logs[2], /^caught .*state_unsafe_mutation/);
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
	}
});
