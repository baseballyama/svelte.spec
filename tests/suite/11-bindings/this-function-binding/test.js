import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.function', 'bind.this.destroy'],
	description: 'A function binding for bind:this calls the setter with the element when the getter does not already return it; on destroy the setter is called with null only if the getter returns the element',
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['a DIV', 'b SPAN']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['a DIV', 'b SPAN', 'a null']);
	}
});
