import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write","derived.override.reset"],
	description: "A teardown sees an assigned derived with the value assigned before the flush; after the teardown writes its dependency, the derived is re-evaluated from the written value. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-dependency-written)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['current: 2', 'before dependency write: 10', 'after dependency write: 4']);
	}
});
