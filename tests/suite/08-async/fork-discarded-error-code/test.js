import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-discarded'],
	description: 'The rejection of commit() on a discarded fork has the error code fork_discarded (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'fork_discarded',

	async test({ target, tick }) {
		target.querySelector('button').click();
		await tick();
	}
});
