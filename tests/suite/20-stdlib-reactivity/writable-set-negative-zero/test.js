import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const idle = m.writable(0);
	idle.set(-0);
	assert.ok(Object.is(m.get(idle), 0));
	idle.update(() => -0);
	assert.ok(Object.is(m.get(idle), 0));

	const used = m.writable(0);
	const log = [];
	const off = used.subscribe((v) => log.push(v));
	used.set(-0);
	assert.equal(log.length, 1);
	assert.ok(Object.is(m.get(used), 0));
	off();

	// start may replace the value that was set before
	const started = m.writable(0, (set) => set(9));
	started.set(5);
	assert.equal(m.get(started), 9);
}

export default defineTest({
	spec: ['lib.store.writable.idle-set', 'lib.store.writable.set', 'lib.store.writable.start-set'],
	description:
		'A set to a value that is not a change by SafeNotEqual (-0 on 0) stores nothing, with and without subscribers; a value set before the first subscriber can be replaced by start',
	kind: 'runtime',

	test: run,
	testServer: run
});
