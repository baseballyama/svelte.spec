import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event'],
	description: 'A click on an element of the component bubbles to the window listener of svelte:window (onclick is not delegated)',
	kind: 'runtime',
	html: '<button>inner</button><output>0</output>',
	test({ target, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, '1');
		target.click();
		flushSync();
		assert.equal(output.textContent, '2');
	}
});
