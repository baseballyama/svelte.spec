import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.component'],
	description: 'bind:this on a component assigns an object exposing the component exports, and null when the component is destroyed',
	kind: 'runtime',
	ssrHtml: '<p>child</p><button>hide</button><output>undefined</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'hello 42');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'null');
	}
});
