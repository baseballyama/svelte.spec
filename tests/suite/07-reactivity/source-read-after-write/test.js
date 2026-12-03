import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.source.read-after-write', 'reactivity.inv.batching'],
	description: 'Reading a source right after writing it returns the new value, without waiting for a flush',
	kind: 'runtime',
	html: '<button>set</button><output></output>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '5');
	}
});
