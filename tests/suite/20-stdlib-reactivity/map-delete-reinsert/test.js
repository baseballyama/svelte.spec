import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.get-present', 'lib.reactivity.map.get-absent', 'lib.reactivity.map.get-present-isolated', 'lib.reactivity.map.getorinsert', 'lib.reactivity.map.getorinsert-tracks'],
	description: 'Deleting a key re-runs only its readers; inserting it again re-runs its get and has readers (which read it while it was absent), while readers of other present keys stay untouched; a reader that calls getOrInsert inserts the key again when it re-runs after the deletion, so setting the same value afterwards re-runs nothing (ported from "map.get", "map.has", "map.getOrInsert" and "map.getOrInsertComputed" of src/reactivity/map.test.ts)',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		// after_insert: the log of re-runs when 2 is set again. The get and has readers of 2 re-ran
		// after the deletion while 2 was absent, so they re-run again; the getOrInsert readers
		// inserted 2 with the value 2 when they re-ran, so setting the same value re-runs nothing
		for (const [read, after_insert_expected] of [
			[(map, k) => map.get(k), ['2 2']],
			[(map, k) => map.has(k), ['2 true']],
			[(map, k) => map.getOrInsert(k, k), []],
			[(map, k) => map.getOrInsertComputed(k, (key) => key), []]
		]) {
			const map = new m.SvelteMap([[1, 1], [2, 2], [3, 3]]);
			const log = [];
			const stops = [1, 2, 3].map((k) => m.watch(log, () => `${k} ${read(map, k)}`));
			flushSync();
			const plain = new m.SvelteMap([[1, 1], [2, 2], [3, 3]]);
			assert.deepEqual(log.splice(0), [1, 2, 3].map((k) => `${k} ${read(plain, k)}`));
			map.delete(2);
			flushSync();
			const after_delete = log.splice(0);
			assert.equal(after_delete.length, 1);
			assert.match(after_delete[0], /^2 /);
			map.set(2, 2);
			flushSync();
			const after_insert = log.splice(0);
			assert.deepEqual(after_insert, after_insert_expected);
			assert.equal(map.get(2), 2);
			stops.forEach((s) => s());
		}
	}
});
