import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial'],
	description: 'A null or undefined bound value is shown as the empty string and is not written back when the input is empty',
	kind: 'runtime',
	ssrHtml: '<input /><input /><button>set</button><button>clear</button><output>null undefined</output>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [set, clear] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, '');
		assert.equal(b.value, '');
		assert.equal(output.textContent, 'null undefined');
		set.click();
		flushSync();
		assert.equal(a.value, 'x');
		clear.click();
		flushSync();
		assert.equal(a.value, '');
		assert.equal(b.value, '');
		assert.equal(output.textContent, 'undefined null');
	}
});
