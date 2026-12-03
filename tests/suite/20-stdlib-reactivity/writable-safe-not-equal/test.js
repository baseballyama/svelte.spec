import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(NaN);
	const log = [];
	s.subscribe((v) => log.push(typeof v === 'number' ? String(v) : typeof v));
	s.set(NaN);
	const o = {};
	s.set(o);
	s.set(o);
	s.set(1);
	s.set(1);
	s.set('1');
	const f = () => {};
	s.set(f);
	s.set(f);
	s.set(null);
	s.set(null);
	s.set(undefined);
	s.set(undefined);
	s.set(-0);
	s.set(0);
	assert.deepEqual(log, ['NaN', 'object', 'object', '1', 'string', 'function', 'function', 'object', 'undefined', '0']);
}

export default defineTest({
	spec: ["lib.store.safe-not-equal"],
	description: "set notifies only if SafeNotEqual: equal primitives and NaN to NaN do not notify, objects and functions always do",
	kind: "runtime",

	test: run,
	testServer: run
});
