import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.commit'],
	description: 'The instance script of a component created by a fork runs in the fork, sees the forked values, and is not run again when the fork is committed (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		target.querySelector('button')?.click();
		await new Promise((r) => setTimeout(r, 5));
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>fork</button> universe');
		assert.deepEqual(logs, ['universe', 'universe']);
	}
});
