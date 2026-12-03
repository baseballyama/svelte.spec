import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.size', 'lib.reactivity.map.constructor'],
	description: 'size readers re-run on the first change of a map constructed empty, and on the deletion of the last entry and on clear of a map constructed with entries (the size is tracked from construction)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const log = [];
		const empty = new m.SvelteMap();
		const stops = [m.watch(log, () => `empty ${empty.size}`)];
		const one = new m.SvelteMap([['a', 1]]);
		stops.push(m.watch(log, () => `one ${one.size}`));
		const two = new m.SvelteMap([['a', 1], ['b', 2]]);
		stops.push(m.watch(log, () => `two ${two.size}`));
		flushSync();
		assert.deepEqual(log.splice(0), ['empty 0', 'one 1', 'two 2']);
		empty.set('x', 1);
		flushSync();
		assert.deepEqual(log.splice(0), ['empty 1']);
		one.delete('a');
		flushSync();
		assert.deepEqual(log.splice(0), ['one 0']);
		two.clear();
		flushSync();
		assert.deepEqual(log.splice(0), ['two 0']);
		stops.forEach((s) => s());
	}
});
