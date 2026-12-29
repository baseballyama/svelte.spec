import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.remove-content', 'svelte-boundary.failed', 'api.hydrate.adopt'],
	description:
		'When the content of a boundary throws while it is created, after a snippet was rendered inside an element of the content, the boundary handles the exception, also during hydration, and the rest of the component keeps its server nodes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, mode, instance, tick, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>x</p><i>failed: oops</i><p>after</p>');
		if (mode === 'hydrate') {
			assert.ok(instance.server);
			assert.equal(target.querySelector('p'), instance.server);
		}
	}
});
