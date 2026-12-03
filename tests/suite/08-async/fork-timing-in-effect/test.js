import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.timing'],
	description: 'Calling fork() while an effect is running throws fork_timing (client only)',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'fork_timing'
});
