import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.no-boundary', 'async.script.effects-after-await'],
	description: 'Without a boundary, an error thrown by a step of the instance script after a top-level await is reported as uncaught (the error here is fork_timing, since fork() is called while the component effect is active again after the await; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'fork_timing',

	async test({ tick }) {
		await tick();
		await tick();
	}
});
