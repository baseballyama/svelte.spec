import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.builtins.subclass', 'lib.reactivity.map.delete-absent'],
	description: 'forEach of SvelteMap and SvelteSet calls the callback with the arguments and the this value of the built-in method, and delete returns whether an entry was removed (ported from "map.forEach", "map.delete", "set.forEach" and "set.delete" of src/reactivity)',
	kind: 'runtime',

	test({ module: m, assert }) {
		const map = new m.SvelteMap([[1, 'a'], [2, 'b']]);
		const this_arg = {};
		const log = [];
		map.forEach(function (...args) {
			log.push([...args, this]);
		}, this_arg);
		assert.deepEqual(log, [[ 'a', 1, map, this_arg ], [ 'b', 2, map, this_arg ]]);
		assert.equal(map.delete(2), true);
		assert.equal(map.delete(2), false);
		assert.deepEqual([...map.values()], ['a']);

		const set = new m.SvelteSet([1, 2]);
		const slog = [];
		set.forEach(function (...args) {
			slog.push([...args, this]);
		}, this_arg);
		assert.deepEqual(slog, [[1, 1, set, this_arg], [2, 2, set, this_arg]]);
		assert.equal(set.delete(2), true);
		assert.equal(set.delete(2), false);
		assert.deepEqual([...set], [1]);
	}
});
