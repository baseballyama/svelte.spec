import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.subscribe-untracked"],
	description: "subscribe is called without tracking: a derived that first subscribes does not depend on state read by subscribe",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<button>n</button><p>v</p>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['derived run']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['derived run']);
	}
});
