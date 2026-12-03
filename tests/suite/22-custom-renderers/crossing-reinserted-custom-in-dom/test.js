import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.cross.teardown', 'renderer.cross.node', 'renderer.cross.per-instance', 'renderer.cross.reactivity', 'renderer.server.hydrate'],
	description: 'Custom renderer content inside DOM content, in an if branch that also has text, is removed with the branch (its host node and the text) and destroy is called; shown again, a new crossing is created at the same position; prop updates reach it (server: the component that uses a custom renderer renders nothing)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<div><p>before</p>text: <custom-root></custom-root><p>after</p></div>',
	ssrHtml: '<div><p>before</p>text: <p>after</p></div>',
	test({ assert, target, instance, flushSync }) {
		const { rstate: state } = instance;
		const content = (m) => `<div><p>before</p>text: <custom-root><b>${m}</b></custom-root><p>after</p></div>`;
		assert.equal(serialize(target), content('hello'));
		const p = target.querySelector('p');

		instance.toggle();
		flushSync();
		assert.equal(serialize(target), '<div><p>before</p><p>after</p></div>');
		assert.equal(state.open, 0);

		instance.toggle();
		flushSync();
		assert.equal(state.connections.length, 2);
		assert.equal(state.open, 1);
		assert.equal(serialize(target), content('hello'));

		instance.set('updated');
		flushSync();
		assert.equal(serialize(target), content('updated'));
		assert.equal(target.querySelector('p'), p);
	}
});
