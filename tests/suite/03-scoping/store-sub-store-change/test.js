import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.store-change"],
	description: "When the store variable holds another store, the old store is unsubscribed and the new one subscribed",
	kind: 'runtime',
	html: "<button>switch</button><p>A</p>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['a: subscribe']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>switch</button><p>B</p>');
		assert.deepEqual(logs, ['a: subscribe', 'a: unsubscribe', 'b: subscribe']);
	}
});
