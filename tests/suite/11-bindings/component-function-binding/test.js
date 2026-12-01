import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.function'],
	description: 'A getter/setter pair on a component: reads of the prop call the getter, writes call the setter',
	kind: 'runtime',
	html: '<button>START</button><output>start</output>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['set from child']);
		assert.equal(output.textContent, 'from child');
		assert.equal(button.textContent, 'FROM CHILD');
	}
});
