import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.tostore.update'],
	description:
		'get runs once in a flush for all the changes made before it, and again in the same flush when a subscriber writes a signal that get reads',
	kind: 'runtime',
	modes: ['client'],
	isolate: true, // a legacy component of another test changes a flag of the whole process (sec-annex-f-unsafe-mutation)
	test({ module: m, assert, flushSync }) {
		const stop = m.store.subscribe((v) => {
			m.log.push('run ' + v);
			if (v === 2) m.set(3);
		});
		m.log.length = 0;
		m.set(1);
		m.set(2);
		assert.deepEqual(m.log, []);
		flushSync();
		assert.deepEqual(m.log, ['get 2', 'run 2', 'get 3', 'run 3']);
		stop();
	}
});
