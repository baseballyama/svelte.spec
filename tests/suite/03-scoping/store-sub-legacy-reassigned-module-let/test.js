import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.legacy-reassigned-let"],
	description: "In legacy mode, a reassigned module-script let that holds the store of a store subscription is reactive (client only: the module-script binding is shared by all modes of the test)",
	kind: 'runtime',
	modes: ["client"],
	compileOptions: {runes: false},
	html: "<button>switch</button><p>A</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'B');
		assert.deepEqual(logs.slice(-2), ['a: unsubscribe', 'b: subscribe']);
	}
});
