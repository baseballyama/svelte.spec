import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.runtime.spread'],
	description: 'Applying a spread attribute of a bound select again does not change its selection (from the Svelte test spread-element-input-select)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [select] = target.querySelectorAll('select');
		const [button] = target.querySelectorAll('button');
		assert.deepEqual([...select.options].map((o) => o.selected), [true, false]);
		button.click();
		flushSync();
		assert.deepEqual([...select.options].map((o) => o.selected), [true, false]);
	}
});
