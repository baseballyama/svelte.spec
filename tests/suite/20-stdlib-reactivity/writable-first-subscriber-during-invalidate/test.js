import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	let starts = 0;
	const s = m.writable(0, () => {
		starts += 1;
	});
	const off = s.subscribe(
		() => {},
		() => {
			off();
			s.subscribe((v) => log.push(v));
		}
	);
	s.set(1);
	assert.equal(starts, 2);
	assert.deepEqual(log, [1, 1]);

	// a subscriber that is unsubscribed again before it is visited is not notified
	log.length = 0;
	const t = m.writable(0);
	t.subscribe(
		() => {},
		() => t.subscribe((v) => log.push(v))()
	);
	t.set(1);
	assert.deepEqual(log, [1]);
}

export default defineTest({
	spec: ['lib.store.writable.start-set', 'lib.store.writable.invalidate-subscribe'],
	description:
		'A subscriber that an invalidate callback subscribes is notified a second time also when it is the first subscriber of a restarted store, but not when it is unsubscribed before set visits it',
	kind: 'runtime',

	test: run,
	testServer: run
});
