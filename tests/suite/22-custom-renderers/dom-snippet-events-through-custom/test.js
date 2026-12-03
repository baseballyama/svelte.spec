import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.dom-container-events', 'renderer.snippet.cross'],
	description: 'DOM children passed to a component that uses a custom renderer are rendered back into a DOM container (DOM > custom > DOM); a delegated event attribute in them works although the container is outside the mount target, and the DOM state updates (server: the component that uses a custom renderer renders nothing)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<custom-root></custom-root> <p>0</p>',
	ssrHtml: '<p>0</p>',
	test({ assert, target, flushSync }) {
		assert.equal(serialize(target), '<custom-root><scene><dom-host><button>0</button></dom-host></scene></custom-root> <p>0</p>');
		const root = target.querySelector('custom-root').__root;
		const container = root.children.find((n) => n.name === 'scene').children.find((n) => n.name === 'dom-host').dom;
		assert.equal(target.contains(container), false);
		container.querySelector('button').click();
		flushSync();
		assert.equal(serialize(target), '<custom-root><scene><dom-host><button>1</button></dom-host></scene></custom-root> <p>1</p>');
	}
});
