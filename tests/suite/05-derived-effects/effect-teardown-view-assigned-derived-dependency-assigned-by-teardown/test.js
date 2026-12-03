import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write","derived.override.reset"],
	description: "A teardown sees assigned deriveds with the values assigned before the flush, not those assigned by the event handler; after the teardown writes a source, a derived whose dependency chain changed is re-evaluated while one whose dependencies kept their values keeps its assigned value. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-assigned-dependency)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['before: 100 200', 'after: 8 200']);
	}
});
