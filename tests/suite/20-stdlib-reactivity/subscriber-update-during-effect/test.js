import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update'],
	description: 'An effect that calls update in its first run, after it called subscribe, runs again (client only: effects do not run on the server; isolated because the reference disables self-invalidation outside a component once a legacy component was loaded)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	test({ module, assert, flushSync }) {
		const log = [];
		const stop = module.run(log);
		flushSync();
		assert.deepEqual(log, [0, 1]);
		stop();
	}
});
