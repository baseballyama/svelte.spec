import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const count = m.writable(0);
	const a = m.derived(count, (c) => `a${c}`);
	const b = m.derived(count, (c) => `b${c}`);
	const both = m.derived([a, b, count], ([x, y, c]) => `${x}${y}${c}`);
	const log = [];
	const u = both.subscribe((v) => log.push(v));
	count.set(1);
	assert.deepEqual(log, ['a0b00', 'a1b11']);
	u();
	const lastname = m.writable('Jekyll');
	const firstname = m.derived(lastname, (n) => (n === 'Jekyll' ? 'Henry' : 'Edward'));
	const full = m.derived([firstname, lastname], (n) => n.join(' '));
	const names = [];
	const u2 = full.subscribe((v) => names.push(v));
	lastname.set('Hyde');
	assert.deepEqual(names, ['Henry Jekyll', 'Edward Hyde']);
	u2();
}

export default defineTest({
	spec: ["lib.store.derived.glitch-free"],
	description: "A derived store whose dependencies share an ancestor is recomputed once per change, never with a mix of old and new values",
	kind: "runtime",

	test: run,
	testServer: run
});
