import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	const s = m.writable(0);
	s.subscribe((v) => {
		log.push(v);
		if (v === 0) s.set(1);
	});
	log.push('subscribed');
	assert.deepEqual(log, [0, 1, 'subscribed']);

	// the values set by start are not delivered, those set by the first call of run are
	log.length = 0;
	const t = m.writable(0, (set) => {
		set(1);
		set(2);
	});
	t.subscribe((v) => {
		log.push(v);
		if (v === 2) t.set(3);
	});
	log.push('subscribed');
	assert.deepEqual(log, [2, 3, 'subscribed']);
}

export default defineTest({
	spec: ['lib.store.writable.initial', 'lib.store.writable.start-set'],
	description: 'subscribe calls run once with the current value; when that call sets the store, the new subscriber receives the new value too before subscribe returns',
	kind: 'runtime',

	test: run,
	testServer: run
});
