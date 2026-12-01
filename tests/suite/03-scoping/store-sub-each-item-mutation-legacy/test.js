import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'In legacy mode, assigning an each item whose collection reads a store subscription writes the array element and calls set',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>w</button><p>a</p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['items: subscribe', 'items: set [{"n":"w"}]']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'w');
	}
});
