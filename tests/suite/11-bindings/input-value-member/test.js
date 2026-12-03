import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.member'],
	description: 'A member expression binding reads and assigns the property denoted by the expression; a computed key is evaluated again when it changes after setup, so the input then shows and assigns the new property',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'a');
		assert.equal(b.value, 'y');

		a.value = 'b';
		a.dispatchEvent(new window.Event('input'));
		b.value = 'z';
		b.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'b x,z');

		button.click();
		flushSync();
		assert.equal(b.value, 'x');

		b.value = 'w';
		b.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'b w,z');
		assert.equal(b.value, 'w');
	}
});
