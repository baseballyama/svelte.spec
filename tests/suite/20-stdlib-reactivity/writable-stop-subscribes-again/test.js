import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	let runs = 0;
	let inner;
	const s = m.writable(0, (set) => {
		const n = ++runs;
		log.push(`start ${n}`);
		set(n * 10);
		return () => {
			log.push(`stop ${n}`);
			if (n === 1) inner = s.subscribe((v) => log.push(v));
		};
	});
	const off = s.subscribe(() => {});
	assert.deepEqual(log, ['start 1']);

	// the store is stopping: the set of the second start notifies the new subscriber
	log.length = 0;
	off();
	assert.deepEqual(log, ['stop 1', 'start 2', 20, 20]);

	// the store has a subscriber but is not started
	log.length = 0;
	s.set(1);
	assert.deepEqual(log, []);
	assert.equal(m.get(s), 1);
	inner();
	assert.deepEqual(log, []);

	// the next first subscriber starts it again
	const last = s.subscribe((v) => log.push(v));
	s.set(2);
	last();
	assert.deepEqual(log, ['start 3', 30, 2, 'stop 3']);
}

export default defineTest({
	spec: ['sec-storesubscribe', 'lib.store.writable.set', 'lib.store.writable.start-set', 'lib.store.writable.stop'],
	description:
		'A stop function that subscribes to its own store: a set by the start function that this calls is delivered, and afterwards the store has a subscriber but is not started, so set does not notify it, until the number of subscribers goes from zero to one again',
	kind: 'runtime',

	test: run,
	testServer: run
});
