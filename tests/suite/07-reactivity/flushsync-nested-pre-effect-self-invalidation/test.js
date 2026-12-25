import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'reactivity.inv.no-lost-updates', 'batch.flushsync.applies'],
	description: 'A pre effect that increments a source it reads runs until it has seen the last value, also when a user effect calls flushSync() during the same flush (expected failure: the reference does not run the pre effect again after the nested flush, so it never sees 4; client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	test({ target, assert, flushSync, logs }) {
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>4</p>');
		assert.deepEqual(logs, [1, 2, 3, 4]);
	}
});
