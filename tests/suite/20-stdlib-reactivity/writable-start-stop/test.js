import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	const s = m.writable(0, (set, update) => {
		log.push(`start ${typeof set} ${typeof update}`);
		return () => log.push('stop');
	});
	assert.deepEqual(log, []);
	const u1 = s.subscribe((v) => log.push(`a${v}`));
	const u2 = s.subscribe((v) => log.push(`b${v}`));
	u1();
	assert.deepEqual(log, ['start function function', 'a0', 'b0']);
	u2();
	assert.deepEqual(log.slice(3), ['stop']);
	s.subscribe(() => {})();
	assert.deepEqual(log.slice(4), ['start function function', 'stop']);
}

export default defineTest({
	spec: ["lib.store.writable.start","lib.store.writable.stop"],
	description: "start runs when the first subscriber subscribes, before run; its return value runs when the last unsubscribes; a new subscriber starts again",
	kind: "runtime",

	test: run,
	testServer: run
});
