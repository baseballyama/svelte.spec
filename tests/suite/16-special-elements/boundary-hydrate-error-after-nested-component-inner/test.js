import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.failed', 'api.hydrate.adopt'],
	description:
		'When the content of a boundary inside another boundary throws while it is created, after a component inside an element of the content was created, the inner boundary handles the exception, also during hydration, and the outer boundary is not affected and keeps its server nodes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, mode, instance, logs, tick, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>x</p><i>inner failed</i><p>content</p><p>after</p>');
		assert.deepEqual(logs, [['inner', 'oops']]);
		if (mode === 'hydrate') {
			assert.ok(instance.server);
			assert.equal(target.querySelector('p'), instance.server);
		}
	}
});
