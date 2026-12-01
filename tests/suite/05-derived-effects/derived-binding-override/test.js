import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.binding'],
	description: 'Writes of a bind: directive to a let derived override it until one of its dependencies changes',
	kind: 'runtime',
	html: '<input /><button>reset</button><p>A</p>',
	ssrHtml: '<input value="A" /><button>reset</button><p>A</p>',
	test({ assert, target, flushSync, window }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		assert.equal(input.value, 'A');
		input.value = 'typed';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>typed</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>B</p>');
		assert.equal(input.value, 'B');
	}
});
