import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'A write rooted at the context of an each block whose collection reads a store subscription calls set with the current value of the store (runes mode)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<input /><button>z</button><p>a</p>',
	ssrHtml: '<input value="a" /><button>z</button><p>a</p>',

	test({ target, assert, logs, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.deepEqual(logs, ['items: subscribe', 'items: set [{"n":"b"}]']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'b');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['items: subscribe', 'items: set [{"n":"b"}]', 'items: set [{"n":"z"}]']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'z');
		assert.equal(input.value, 'z');
	}
});
