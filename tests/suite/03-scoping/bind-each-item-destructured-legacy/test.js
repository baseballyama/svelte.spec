import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.each-item'],
	description: 'Near miss: in legacy mode, bind: to a name of a destructured each context is accepted and writes the element',
	kind: 'runtime',
	html: '<input><p>a</p>',
	ssrHtml: '<input value="a"><p>a</p>',

	test({ target, assert, flushSync, window }) {
		const input = target.querySelector('input');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<input><p>b</p>');
	}
});
