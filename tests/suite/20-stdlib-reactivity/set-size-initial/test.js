import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.size', 'lib.reactivity.set.constructor'],
	description: 'size readers re-run on the first add to a set constructed empty, and on the deletion of the last element and on clear of a set constructed with elements; size returns the number of elements from construction',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const log = [];
		const empty = new m.SvelteSet();
		const one = new m.SvelteSet([1, 1]);
		const two = new m.SvelteSet([1, 2]);
		assert.deepEqual([empty.size, one.size, two.size], [0, 1, 2]);
		const stops = [
			m.watch(log, () => `empty ${empty.size}`),
			m.watch(log, () => `one ${one.size}`),
			m.watch(log, () => `two ${two.size}`)
		];
		flushSync();
		assert.deepEqual(log.splice(0), ['empty 0', 'one 1', 'two 2']);
		empty.add('x');
		flushSync();
		assert.deepEqual(log.splice(0), ['empty 1']);
		one.delete(1);
		flushSync();
		assert.deepEqual(log.splice(0), ['one 0']);
		two.clear();
		flushSync();
		assert.deepEqual(log.splice(0), ['two 0']);
		stops.forEach((s) => s());
	}
});
