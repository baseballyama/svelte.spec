import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-sync', 'ce.compile.accessor-sync', 'ce.data.svelte-element'],
	description: 'When flushSync() applies a parent update that sets a declared prop of a host (whose accessor flushes), the host is updated and the other parts of the parent update, such as an each block, are applied too (client only)',
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, target, tick, flushSync }) {
		await tick();
		const el = target.querySelector('ce-t-set-during-flush');
		target.querySelector('button').click();
		flushSync();
		assert.equal(el.shadowRoot.textContent.trim(), '2');
		const [output] = target.querySelectorAll('span');
		assert.equal(output.textContent, '2');
		await tick();
		assert.equal(target.querySelector('span').textContent, '2');
	}
});
