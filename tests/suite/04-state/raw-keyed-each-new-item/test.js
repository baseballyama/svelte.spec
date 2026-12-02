import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.raw.no-proxy"],
	description: "Reassigning a raw array with a copy keeps the item objects as they are, so a keyed each re-evaluates only the new item (port of runtime-runes/each-updates-raw)",
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['a', 'b', 'c']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['a', 'b', 'c', 'd']);
	}
});
