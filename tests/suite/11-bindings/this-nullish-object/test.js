import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.nullish-object'],
	description: 'When an intermediate object of the bind:this member chain becomes undefined, destroying the element reads the chain as undefined and neither throws nor assigns',
	kind: 'runtime',
	ssrHtml: '<div></div><button>hide</button><output>[object Object]</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.equal(target.querySelectorAll('div').length, 0);
		assert.equal(output.textContent, 'undefined');
	}
});
