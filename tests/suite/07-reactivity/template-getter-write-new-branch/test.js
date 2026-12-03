import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write', 'reactivity.inv.no-lost-updates'],
	description: 'A getter reached by a member access in a template expression of a newly created branch may write state; the write is applied and later flushes keep working (ported from the svelte sample new-branch-reschedule; client only: the module state is shared between modes)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, assert, tick }) {
		const [open, close, increment] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		open.click();
		await tick();
		assert.htmlEqual(div.innerHTML, 'open (width: 42)');
		increment.click();
		await tick();
		assert.htmlEqual(increment.innerHTML, '1');
		assert.htmlEqual(div.innerHTML, 'open (width: 42)');
		close.click();
		await tick();
		assert.htmlEqual(div.innerHTML, 'closed');
	}
});
