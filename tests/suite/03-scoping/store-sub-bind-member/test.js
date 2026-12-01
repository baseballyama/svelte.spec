import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.bind', 'store.sub.mutate'],
	description: 'bind: to a member of a store subscription mutates the current value and calls set with it',
	kind: 'runtime',
	html: '<input /><p>x</p>',
	ssrHtml: '<input value="x" /><p>x</p>',

	test({ target, assert, logs, flushSync, window }) {
		const input = target.querySelector('input');
		assert.equal(input.value, 'x');
		input.value = 'y';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', 's: set {"a":"y"}']);
		assert.htmlEqual(target.querySelector('p').innerHTML, 'y');
	}
});
