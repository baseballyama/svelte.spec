import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.cross.mount-dom-target"],
	description: "Mounting a component that uses a custom renderer into a DOM target without the renderer option renders it across a crossing",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		modes: ['client'],
		html: '<custom-root></custom-root>',
		test({ assert, target, instance }) {
			assert.equal(serialize(target), '<custom-root><box>1</box></custom-root>');
			assert.equal(instance.get(), 1);
		}
});
