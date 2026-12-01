import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.number', 'bind.server.value'],
	description: 'For number and range inputs the bound value is the input value converted with ToNumber, and the empty string becomes null',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="5" /><input type="range" value="3" min="0" max="10" /><output>number:5 number:3</output>',

	test({ target, assert, flushSync }) {
		const [n, r] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(n.value, '5');
		assert.equal(r.value, '3');

		n.value = '1.5e1';
		n.dispatchEvent(new window.Event('input'));
		r.value = '7';
		r.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'number:15 number:7');

		n.value = '';
		n.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'object:null number:7');
	}
});
