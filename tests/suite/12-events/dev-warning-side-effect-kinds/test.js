import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.dev-warning', 'event.handler.nullish'],
	description: 'Dev mode: a nullish handler value warns only when the handler expression has side effects (assignment, call, or a sequence containing one), not for a literal, a sequence without side effects, or a conditional expression',
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	modes: ['client', 'hydrate'],
	runtimeWarnings: ['event_handler_invalid', 'event_handler_invalid', 'event_handler_invalid'],
	// test() inspects the warnings itself
	level: 'diagnostic',
	test({ target, assert, warnings }) {
		const counts = {};
		for (const id of ['assign', 'seq-effect', 'seq-pure', 'call', 'null', 'cond']) {
			const before = warnings.length;
			target.querySelector('#' + id).click();
			counts[id] = warnings.length - before;
		}
		assert.deepEqual(counts, { assign: 1, 'seq-effect': 1, 'seq-pure': 0, call: 1, null: 0, cond: 0 });
	}
});
