import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.has-present', 'lib.reactivity.set.has-absent'],
	description: 'Deleting an element re-runs the readers of has for it; adding it again re-runs them again; readers of has for another present element are untouched (ported from "not invoking reactivity when value is not in the set after changes" of src/reactivity/set.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1, 2]);
		const log = [];
		const stops = [1, 2, 3].map((v) => m.watch(log, () => `has ${v} ${set.has(v)}`));
		flushSync();
		assert.deepEqual(log.splice(0), ['has 1 true', 'has 2 true', 'has 3 false']);
		set.delete(2);
		flushSync();
		const after_delete = log.splice(0);
		assert.ok(after_delete.includes('has 2 false'));
		assert.ok(!after_delete.some((l) => l.startsWith('has 1')));
		set.add(2);
		flushSync();
		const after_add = log.splice(0);
		assert.ok(after_add.includes('has 2 true'));
		assert.ok(!after_add.some((l) => l.startsWith('has 1')));
		stops.forEach((s) => s());
	}
});
