import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.no-flush', 'ce.lifecycle.host'],
	description: 'Ported from custom-elements-samples/effect-sequence: the $effect of a hosted instance runs after the microtask that creates the instance, so a listener added after the creation receives the event it dispatches on $host() (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-effect-dispatch></ce-t-effect-dispatch>';
		let changed = 0;
		await Promise.resolve();
		host.addEventListener('change', () => changed++);
		assert.equal(changed, 0);
		await Promise.resolve();
		assert.equal(changed, 1);
		host.remove();
	}
});
