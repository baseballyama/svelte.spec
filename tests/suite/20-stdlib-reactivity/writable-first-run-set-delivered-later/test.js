import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	/** Subscribes a callback to s that sets s to 1 when it receives 0. */
	const join = (s, log) => {
		s.subscribe((v) => {
			log.push(v);
			if (v === 0) s.set(1);
		});
		log.push('subscribed');
	};

	// by the start function: the store is not started, so the set notifies nobody
	let log = [];
	const own = m.writable(0, () => join(own, log));
	own.subscribe((v) => log.push(`outer ${v}`));
	assert.deepEqual(log, [0, 'subscribed', 'outer 1']);

	// during a delivery: the notification is queued
	log = [];
	const a = m.writable(0);
	const b = m.writable(0);
	a.subscribe((v) => v === 1 && join(b, log));
	a.set(1);
	assert.deepEqual(log, [0, 'subscribed', 1]);

	// by an invalidate callback after another subscriber was enqueued: the same
	log = [];
	const c = m.writable(0);
	const d = m.writable(0);
	c.subscribe(() => {});
	c.subscribe(
		() => {},
		() => join(d, log)
	);
	c.set(1);
	assert.deepEqual(log, [0, 'subscribed', 1]);
}

export default defineTest({
	spec: ['lib.store.writable.initial', 'lib.store.writable.set', 'lib.store.queue.reentrant'],
	description:
		'A set made by the first run call notifies the new subscriber only if the store is started, and after subscribe returned if notifications are queued already (during a delivery, or in an invalidate callback after another subscriber was enqueued)',
	kind: 'runtime',

	test: run,
	testServer: run
});
