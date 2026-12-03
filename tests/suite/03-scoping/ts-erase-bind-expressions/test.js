import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.erase.expressions', 'ts.erase.static'],
	description: 'An as expression or non-null assertion around the expression of bind: and around rune calls is erased: the binding targets the operand, in both directions (bind:this sets it, and typing into a bound input writes through to it)',
	kind: 'runtime',
	html: '1 2 <div></div><div></div><input type="number"><input type="number"><p>DIV DIV</p><output>1 2</output>',
	ssrHtml: '1 2 <div></div><div></div><input type="number" value="1"><input type="number" value="2"><p></p><output>1 2</output>',

	test({ target, assert, flushSync, window }) {
		const [i1, i2] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(i1.value, '1');
		assert.equal(i2.value, '2');
		i1.value = '4';
		i1.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(output.innerHTML, '4 2');
		i2.value = '5';
		i2.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(output.innerHTML, '4 5');
	}
});
