import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0);
	const log = [];
	const f = (v) => log.push(`f${v}`);
	const u1 = s.subscribe((v) => log.push(`a${v}`));
	const u2 = s.subscribe(f);
	const u3 = s.subscribe(f);
	log.length = 0;
	s.set(1);
	assert.deepEqual(log, ['a1', 'f1', 'f1']);
	u1();
	u2();
	u3();
}

export default defineTest({
	spec: ["lib.store.writable.set","lib.store.writable.order"],
	description: "set notifies every subscriber synchronously, in subscription order; a function subscribed twice is called twice",
	kind: "runtime",

	test: run,
	testServer: run
});
