import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.timing'],
	description: 'Calling fork() inside the function passed to another fork() throws fork_timing (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'fork_timing',

	test({ target }) {
		target.querySelector('button').click();
	}
});
