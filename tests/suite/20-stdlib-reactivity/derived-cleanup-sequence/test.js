import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const num = m.writable(1);
	const values = [];
	const cleaned_up = [];
	const d = m.derived(num, ($num, set) => {
		set($num * 2);
		return () => cleaned_up.push($num);
	});
	num.set(2);
	const unsubscribe = d.subscribe((v) => values.push(v));
	num.set(3);
	num.set(4);
	assert.deepEqual(values, [4, 6, 8]);
	assert.deepEqual(cleaned_up, [2, 3]);
	unsubscribe();
	assert.deepEqual(cleaned_up, [2, 3, 4]);

	const other = m.writable(1);
	const kept = [];
	const e = m.derived(other, ($n, set) => {
		set($n * 2);
		return {};
	});
	other.set(2);
	const u = e.subscribe((v) => kept.push(v));
	other.set(3);
	other.set(4);
	u();
	assert.deepEqual(kept, [4, 6, 8]);
}

export default defineTest({
	spec: ['lib.store.derived.cleanup', 'lib.store.derived.lazy'],
	description: 'A dependency written before the derived store has subscribers does not call its callback; once started, each cleanup runs before the next call and the last on stop (ported from tests/store "calls a cleanup function" and "discards non-function return values")',
	kind: 'runtime',

	test: run,
	testServer: run
});
