import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props-reactive', 'legacy.let.default', 'legacy.let.named-slot'],
	description: 'Slot content in a legacy component, immutable or not, is updated when a legacy child mutates in place the object that it passes as a slot prop',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const texts = () => [...target.querySelectorAll('p')].map((p) => p.textContent);
		assert.deepEqual(texts(), ['1', '1', '1', '1 1']);
		for (const button of target.querySelectorAll('button')) button.click();
		flushSync();
		assert.deepEqual(texts(), ['2', '2', '2', '2 2']);
	}
});
