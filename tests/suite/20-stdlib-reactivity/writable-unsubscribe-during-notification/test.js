import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0);
	const log = [];
	let u2;
	s.subscribe((v) => {
		log.push(`a${v}`);
		if (v === 1) {
			u2();
			s.subscribe((w) => log.push(`c${w}`));
		}
	});
	u2 = s.subscribe((v) => log.push(`b${v}`));
	log.length = 0;
	s.set(1);
	s.set(2);
	assert.deepEqual(log, ['a1', 'c1', 'b1', 'a2', 'c2']);
}

export default defineTest({
	spec: ["lib.store.queue.snapshot"],
	description: "The subscribers of a notification are those subscribed when set was called, even if one unsubscribes or a new one subscribes during it",
	kind: "runtime",

	test: run,
	testServer: run
});
