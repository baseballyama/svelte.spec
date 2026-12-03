import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration', 'legacy.reactive.self-invalidation'],
	description: 'An implicitly declared binding may read its own previous value; the statement does not run again because of its own write (ported from runtime-legacy/reactive-values-implicit-self-dependency)',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="1"><p>1 / 1</p>',
	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		assert.equal(input.value, '1');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 / 1');
		input.value = '3';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3 / 3');
		input.value = '2';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 / 3');
	}
});
