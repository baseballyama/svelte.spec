import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.update"],
	description: "Deriveds and effects that read a store subscription depend on the store",
	kind: 'runtime',
	html: "<button>set</button><output>2</output>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['effect', 1]]);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '10');
		assert.deepEqual(logs, [['effect', 1], ['effect', 5]]);
	}
});
