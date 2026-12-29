import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.remove-content', 'svelte-boundary.failed', 'api.hydrate.adopt'],
	description:
		'When the content of a boundary throws while it is created, after a component inside an element of the content was created, the boundary handles the exception, also during hydration: the rest of the component keeps its server nodes and its script runs once',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, mode, instance, logs, tick, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>x</p><i>failed: oops</i><p>after</p>');
		assert.deepEqual(logs, ['script']);
		if (mode === 'hydrate') {
			assert.ok(instance.server);
			assert.equal(target.querySelector('p'), instance.server);
		}
	}
});
