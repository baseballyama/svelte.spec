import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy-timing'],
	description: 'When an if branch is destroyed, an element bound with bind:this in a child component inside it is still assigned while the onDestroy callbacks and $effect teardowns of that component run, and null is assigned afterwards; the same holds for an element of the branch itself',
	kind: 'runtime',
	ssrHtml: '<div></div><p></p><button>hide</button><output>undefined</output>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'P');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'null');
		assert.deepEqual(logs, [
			['onDestroy', 'DIV'],
			['teardown', 'DIV', 'DIV']
		]);
	}
});
