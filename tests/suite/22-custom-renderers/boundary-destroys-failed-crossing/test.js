import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.boundary', 'renderer.cross.teardown'],
	description: 'When a component that uses a custom renderer throws in its script after its crossing was created, the DOM boundary around it shows its failed snippet, and the crossing is destroyed: its host node is removed and destroy is called (server: the component that uses a custom renderer renders nothing, so nothing fails)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	modes: ['client', 'hydrate'],
	html: '<p>oops</p>',
	async test({ assert, target, instance, tick }) {
		await tick();
		assert.equal(serialize(target), '<p>oops</p>');
		assert.equal(target.querySelector('custom-root'), null);
		assert.equal(instance.rstate.connections.length, 1);
		assert.equal(instance.rstate.open, 0);
	}
});
