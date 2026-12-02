import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox'],
	description: 'When the members of a checkbox group are moved by a keyed each block, they keep their checkedness and later changes assign the values of the checked members (from the Svelte test each-block-keyed-bind-group)',
	kind: 'runtime',

	async test({ target, assert, flushSync }) {
		const [vanilla, strawberry, chocolate, lemon] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		const labels = () => [...target.querySelectorAll('label')].map((l) => l.textContent);

		chocolate.click();
		flushSync();
		assert.deepEqual(labels(), ['Chocolate', 'Vanilla', 'Strawberry', 'Lemon']);
		assert.deepEqual([vanilla, strawberry, chocolate, lemon].map((i) => i.checked), [false, false, true, false]);

		await Promise.resolve();
		lemon.click();
		flushSync();
		// the order of the array after members were moved is implementation-defined
		assert.deepEqual(output.textContent.split(',').sort(), ['Chocolate', 'Lemon']);
		assert.deepEqual(labels(), ['Chocolate', 'Lemon', 'Vanilla', 'Strawberry']);
		assert.deepEqual([vanilla, strawberry, chocolate, lemon].map((i) => i.checked), [false, false, true, true]);

		await Promise.resolve();
		chocolate.click();
		flushSync();
		assert.equal(output.textContent, 'Lemon');
		assert.deepEqual(labels(), ['Lemon', 'Vanilla', 'Strawberry', 'Chocolate']);
	}
});
