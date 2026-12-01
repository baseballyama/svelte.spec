import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.legacy-reassigned-let"],
	description: "In legacy mode, a reassigned let that holds the store of a store subscription is reactive, even when only $name is read in the template",
	kind: 'runtime',
	compileOptions: {runes: false},
	html: "<button>switch</button><p>A</p>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['a: subscribe']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'B');
		assert.deepEqual(logs, ['a: subscribe', 'a: unsubscribe', 'b: subscribe']);
	}
});
