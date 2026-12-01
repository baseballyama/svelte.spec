import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.contract-object","store.sub.unsubscribe-destroy"],
	description: "subscribe may return an object with an unsubscribe method, which is called with the object as this",
	kind: 'runtime',
	modes: ["client","hydrate"],
	html: "<button>hide</button><p>rx</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['unsubscribe', true]]);
	}
});
