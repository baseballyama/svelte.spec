import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0);
	const t = m.writable('x');
	const log = [];
	s.subscribe((v) => {
		log.push(`a${v}`);
		if (v === 1) {
			s.set(2);
			t.set('y');
		}
	});
	s.subscribe((v) => log.push(`b${v}`));
	t.subscribe((v) => log.push(`t${v}`));
	log.length = 0;
	s.set(1);
	assert.deepEqual(log, ['a1', 'b1', 'a2', 'b2', 'ty']);
}

export default defineTest({
	spec: ["lib.store.queue.reentrant"],
	description: "A set made during a notification is delivered after every pending notification",
	kind: "runtime",

	test: run,
	testServer: run
});
