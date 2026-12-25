import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-assign', 'each.context-pattern'],
	description: 'A context binding with a default value yields the assigned value when it is read again in the same handler',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.equal(button.textContent, '7');
	}
});
