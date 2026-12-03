import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.fork'],
	description: 'A write made in a fork does not call the callback when the fork is created, nor when an unrelated write is flushed while the fork is still pending; committing the fork calls it (no server mode: the test clicks buttons)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, flushSync, logs }) {
		const [create, other, commit] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['init', 0]]);
		create.click();
		flushSync();
		console.log('A');
		other.click();
		flushSync();
		assert.equal(other.textContent, '1');
		console.log('B');
		commit.click();
		flushSync();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(logs, [['init', 0], 'A', 'B', ['update', 1]]);
	}
});
