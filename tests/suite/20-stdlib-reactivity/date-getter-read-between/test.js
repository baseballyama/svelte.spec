import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.date.getter-read-between', 'lib.reactivity.date.getter', 'lib.reactivity.date.getter-isolated', 'lib.reactivity.builtins.untracked'],
	description: 'Writes that change a result and change it back re-run a reaction of the method only if the method was called in between, even outside any reaction: the shared derived compares results when it is evaluated',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const date = new m.SvelteDate(Date.UTC(2020, 0, 1, 10, 0));
		const log = [];
		const stop = m.watch(log, () => date.getUTCHours());
		flushSync();
		assert.deepEqual(log.splice(0), [10]);
		date.setUTCHours(11);
		date.setUTCHours(10);
		flushSync();
		assert.deepEqual(log.splice(0), []);
		date.setUTCHours(11);
		assert.equal(date.getUTCHours(), 11);
		date.setUTCHours(10);
		flushSync();
		assert.deepEqual(log.splice(0), [10]);
		stop();
	}
});
