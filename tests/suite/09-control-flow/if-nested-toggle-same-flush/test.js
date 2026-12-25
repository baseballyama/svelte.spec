import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.same-branch', 'reactivity.inv.no-lost-updates', 'batch.inv.flush-completeness'],
	description: 'When user effects of one flush deselect an inner and then an outer if block and select both again, the content of the inner block shows a value written in the same flush (reduced from the Svelte test nested-if-toggle-same-flush)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [toggle, value] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0');
		flushSync(() => toggle.click());
		assert.equal(output.textContent, '1');
		flushSync(() => value.click());
		assert.equal(output.textContent, '2');
	}
});
