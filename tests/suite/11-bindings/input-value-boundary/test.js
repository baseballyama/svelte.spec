import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial', 'bind.server.value'],
	description: 'Edge values of bind:value: 0 and the empty String are written as such, unicode text is kept, and changing the bound value to null or undefined later empties the input without assigning the bound value',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="0" /><input value="日本語 🎉 é" /><input value="" /><input value="x" /><button>null</button><button>undefined</button><button>number</button><output>string:x number:0</output>',

	test({ target, assert, flushSync }) {
		const [zero, uni, empty, v] = target.querySelectorAll('input');
		const [toNull, toUndefined, toNumber] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(zero.value, '0');
		assert.equal(uni.value, '日本語 🎉 é');
		assert.equal(empty.value, '');
		assert.equal(v.value, 'x');

		toNull.click();
		flushSync();
		assert.equal(v.value, '');
		assert.equal(output.textContent, 'object:null number:0');

		toNumber.click();
		flushSync();
		assert.equal(v.value, '5');
		assert.equal(output.textContent, 'number:5 number:0');

		toUndefined.click();
		flushSync();
		assert.equal(v.value, '');
		assert.equal(output.textContent, 'undefined:undefined number:0');
	}
});
