import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.legacy-reassigned-let"],
	description: "Near miss: in runes mode, reassigning a plain let that holds the store of a store subscription does not update $name",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<button>switch</button><p>A</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'A');
		assert.deepEqual(logs, ['a: subscribe']);
	}
});
