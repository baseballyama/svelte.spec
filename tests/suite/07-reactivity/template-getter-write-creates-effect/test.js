import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write', 'reactivity.effect.children'],
	description: 'A getter reached from a template expression of a new branch that writes state and creates an $effect: the effect runs once, the write is applied, and later flushes keep working (ported from the svelte sample new-branch-reschedule-2; client only: the module state is shared between modes)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, assert, tick, logs }) {
		const [open, close, increment] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		open.click();
		await tick();
		assert.htmlEqual(div.innerHTML, 'open (width: 42)');
		increment.click();
		await tick();
		assert.htmlEqual(div.innerHTML, 'open (width: 42)');
		close.click();
		await tick();
		assert.htmlEqual(div.innerHTML, 'closed');
		assert.deepEqual(logs, ['effect ran']);
	}
});
