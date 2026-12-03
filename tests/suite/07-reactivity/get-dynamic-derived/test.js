import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dynamic', 'reactivity.derived.memo'],
	description: 'After a derived stops reading a source, writes to that source no longer re-evaluate it; the source it now reads does. Development mode: production-mode instances of the reference that earlier tests left with unprocessed batches re-evaluate the derived (07-reactivity/nested-flush-later-derived-memo), and no development-mode test of the suite is known to leave such batches. Client and hydrate: effects do not run on the server',
	compileOptions: { dev: true },
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [useB, a, b] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['evaluate', 'effect 0']);
		useB.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate', 'effect 0', 'evaluate']);
		a.click();
		flushSync();
		assert.deepEqual(logs.splice(0), []);
		b.click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect 1']);
	}
});
