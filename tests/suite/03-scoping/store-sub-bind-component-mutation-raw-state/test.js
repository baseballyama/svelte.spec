import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.bind-component-mutation"],
	description: "Near miss: the same mutation of a prop bound to raw state does not update the parent",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<button>inc</button><p>0</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');
	}
});
