import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.timing'],
	description: 'Calling fork() when state changes have been made but not yet flushed flushes them first, so it does not throw (near miss for fork_timing; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [go, discard] = target.querySelectorAll('button');
		go.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 0');
		// discard the fork, so that no batch is left for later tests
		discard.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 0');
	}
});
