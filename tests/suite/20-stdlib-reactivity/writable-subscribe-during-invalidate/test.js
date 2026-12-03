import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0);
	const log = [];
	let added = false;
	s.subscribe(
		(v) => log.push(`a${v}`),
		() => {
			if (added) return;
			added = true;
			s.subscribe((v) => log.push(`c${v}`));
		}
	);
	s.set(1);
	assert.deepEqual(log, ['a0', 'c1', 'a1', 'c1']);
}

export default defineTest({
	spec: ['lib.store.writable.invalidate-subscribe'],
	description: 'A subscriber added by an invalidate callback during set receives the new value from its own subscribe and again from the delivery',
	kind: 'runtime',

	test: run,
	testServer: run
});
