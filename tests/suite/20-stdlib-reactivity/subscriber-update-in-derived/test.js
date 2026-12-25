import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update', 'lib.reactivity.subscriber.update-unsafe'],
	description:
		'A derived that calls update in untrack after it called subscribe keeps the value of that evaluation until update is called again (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync }) {
		const log = [];
		const { stop, update } = module.run(log);
		flushSync();
		flushSync();
		assert.deepEqual(log, [0]);
		update();
		flushSync();
		assert.deepEqual(log, [0, 1]);
		stop();
	}
});
