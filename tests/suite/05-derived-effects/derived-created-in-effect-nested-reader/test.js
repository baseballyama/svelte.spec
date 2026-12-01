import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.deps.created-in-reaction', 'reactivity.owned.nested-effect'],
	description: 'Without experimental.async, a $derived declared while an effect runs is owned by that run: the effect does not depend on it, but a child effect that reads it does (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['outer 2', 'inner 2']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['outer 2', 'inner 2', 'inner 4']);
	}
});
