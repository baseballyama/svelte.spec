import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.owned.effect-sync', 'reactivity.set.self-invalidation'],
	description: 'Outside experimental async mode, an effect that writes a source it created in the same run, after reading (through a derived created elsewhere) a value computed from that source, is not scheduled again by the write',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, ['run 0']);
	}
});
