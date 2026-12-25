import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.component', 'async.batch.effects'],
	description: 'The content of the root waits for an async expression: when it is shown, the $effect of a component in an if block runs before the $effect of the component that renders it (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1</p>');
		assert.deepEqual(logs, ['child', 'parent']);
	}
});
