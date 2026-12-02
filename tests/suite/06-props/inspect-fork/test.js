import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.fork'],
	description: 'A write made in a fork does not call the callback, neither when the fork is discarded nor when an unrelated write is flushed later; the callback is called when a fork is committed (ported from runtime-runes/inspect-fork-discarded; no server mode: the test clicks buttons)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	test({ target, assert, flushSync, logs }) {
		const [discard, commit, other] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['init', 0]]);
		discard.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0]]);
		other.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0]]);
		commit.click();
		flushSync();
		assert.deepEqual(logs, [['init', 0], ['update', 1]]);
	}
});
