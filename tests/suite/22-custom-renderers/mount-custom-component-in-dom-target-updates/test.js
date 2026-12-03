import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.mount-dom-target', 'renderer.mount.props-exports'],
	description: 'A component that uses a custom renderer mounted into a DOM target without the renderer option returns its exports through the crossing; calling them updates the guest content (client only: the component is mounted into a DOM target)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	modes: ['client'],
	html: '<custom-root></custom-root>',
	test({ assert, target, instance, flushSync }) {
		assert.equal(serialize(target), '<custom-root><counter>0</counter></custom-root>');
		assert.equal(instance.rstate.connections.filter((c) => c.kind === 'embed').length, 1);
		instance.increment();
		flushSync();
		assert.equal(serialize(target), '<custom-root><counter>1</counter></custom-root>');
		instance.increment();
		instance.increment();
		flushSync();
		assert.equal(serialize(target), '<custom-root><counter>3</counter></custom-root>');
	}
});
