import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	// `setter` is the index of the subscriber whose invalidate callback sets the store again
	const check = (setter, expected) => {
		const s = m.writable(0);
		const log = [];
		let done = false;
		for (const i of [0, 1]) {
			s.subscribe(
				(v) => log.push(`${'ab'[i]}${v}`),
				() => {
					if (i !== setter || done) return;
					done = true;
					s.set(5);
				}
			);
		}
		log.length = 0;
		s.set(1);
		assert.deepEqual(log, expected);
	};
	// the queue is empty when a sets the store: the nested set delivers 5, then the outer set delivers 5
	check(0, ['a5', 'b5', 'a5', 'b5']);
	// a is already queued with 1 when b sets the store: the nested set only enqueues
	check(1, ['a1', 'a5', 'b5', 'b5']);
}

export default defineTest({
	spec: ['lib.store.writable.invalidate-set', 'lib.store.writable.set'],
	description: 'When an invalidate callback sets the store again, the nested set is performed completely, and the outer set delivers the later value to that subscriber and to the later ones',
	kind: 'runtime',

	test: run,
	testServer: run
});
