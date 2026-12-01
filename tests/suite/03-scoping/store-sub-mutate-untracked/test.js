import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.mutate"],
	description: "Assigning a member of $s in an effect reads the store value without a dependency: a later set does not re-run the effect",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<button>ext</button><p>3</p>",
	ssrHtml: "<button>ext</button><p>0</p>",

	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['effect run']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '100');
		assert.deepEqual(logs, ['effect run']);
	}
});
