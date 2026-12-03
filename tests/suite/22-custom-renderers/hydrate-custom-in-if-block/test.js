import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.server.hydrate'],
	description: 'After hydration, a component that uses a custom renderer in an if branch next to text is removed with the branch and created again when the branch is shown again, and the hydrated DOM around it is kept (hydrate only: client mode is covered by crossing-reinserted-custom-in-dom)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	modes: ['hydrate'],
	html: '<div>Cool: <custom-root></custom-root></div> <div id="keep-me"></div>',
	test({ assert, target, instance, flushSync }) {
		const keep = target.querySelector('#keep-me');
		assert.equal(serialize(target), '<div>Cool: <custom-root><text>something</text></custom-root></div> <div id="keep-me"></div>');
		instance.toggle();
		flushSync();
		assert.equal(serialize(target), '<div></div> <div id="keep-me"></div>');
		instance.toggle();
		flushSync();
		assert.equal(serialize(target), '<div>Cool: <custom-root><text>something</text></custom-root></div> <div id="keep-me"></div>');
		assert.equal(target.querySelector('#keep-me'), keep);
	}
});
