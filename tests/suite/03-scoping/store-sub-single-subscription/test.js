import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.subscribe-once","store.sub.unsubscribe-destroy","store.sub.contract-function"],
	description: "Several references to $name share one subscription, which is removed when the component is destroyed",
	kind: 'runtime',
	modes: ["client","hydrate"],
	html: "<button>hide</button><p>1</p><p>2</p>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['s: subscribe', ['script', 1]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', ['script', 1], 's: unsubscribe']);
	}
});
