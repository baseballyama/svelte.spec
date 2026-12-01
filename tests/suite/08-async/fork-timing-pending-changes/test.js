import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.timing'],
	description: 'Calling fork() when state changes have been made but not yet flushed flushes them first, so it does not throw (near miss for fork_timing; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 0');
	}
});
