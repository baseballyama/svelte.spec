import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.active-element'],
	description: 'bind:activeElement follows focus changes and returns to the body when focus is removed',
	kind: 'runtime',
	ssrHtml: '<input id="a"><input id="b"><output>none:</output>',
	test({ target, flushSync, assert }) {
		const output = target.querySelector('output');
		const [a, b] = target.querySelectorAll('input');
		assert.equal(output.textContent, 'body:');
		a.focus();
		flushSync();
		assert.equal(output.textContent, 'input:a');
		b.focus();
		flushSync();
		assert.equal(output.textContent, 'input:b');
		b.blur();
		flushSync();
		assert.equal(output.textContent, 'body:');
	}
});
