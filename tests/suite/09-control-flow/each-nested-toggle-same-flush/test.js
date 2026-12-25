import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'reactivity.inv.no-lost-updates', 'batch.inv.flush-completeness'],
	description: 'When user effects of one flush remove an item of an each block, deselect the enclosing if block, and then restore both, the item shows a value written in the same flush (reduced from the Svelte test nested-if-toggle-same-flush)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [toggle, value] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'a0b0');
		flushSync(() => toggle.click());
		assert.equal(output.textContent, 'a1b1');
		flushSync(() => value.click());
		assert.equal(output.textContent, 'a2b2');
	}
});
