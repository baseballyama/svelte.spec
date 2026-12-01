import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.bind-component-mutation"],
	description: "When a component prop is bound to a store subscription, mutating the prop in the child calls set and updates the parent",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<button>inc</button><p>0</p>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		assert.deepEqual(logs, ['form: subscribe', 'form: set {"count":1}']);
	}
});
