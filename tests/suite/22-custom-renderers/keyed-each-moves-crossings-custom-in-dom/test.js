import { defineTest } from '#harness';
import { serialize } from './renderer.js';

const item = (x) => `<custom-root><b>${x}</b></custom-root>`;

export default defineTest({
	spec: ['renderer.cross.node', 'renderer.cross.per-instance', 'renderer.cross.teardown'],
	description: 'When a keyed each block in DOM content reorders items that are custom renderer components, the host nodes of their crossings are moved with the items (the same nodes, no new crossing); removing an item removes its host node and destroys only its crossing (server: the components that use a custom renderer render nothing)',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: `<div>${'<custom-root></custom-root>'.repeat(3)}</div>`,
	ssrHtml: '<div></div>',
	test({ assert, target, instance, flushSync }) {
		const { rstate: state } = instance;
		assert.equal(serialize(target), `<div>${item('a')}${item('b')}${item('c')}</div>`);
		const [a, b, c] = target.querySelectorAll('custom-root');
		instance.reverse();
		flushSync();
		assert.equal(serialize(target), `<div>${item('c')}${item('b')}${item('a')}</div>`);
		assert.deepEqual([...target.querySelectorAll('custom-root')], [c, b, a]);
		assert.equal(state.connections.length, 3);
		instance.removeMiddle();
		flushSync();
		assert.equal(serialize(target), `<div>${item('c')}${item('a')}</div>`);
		assert.deepEqual([...target.querySelectorAll('custom-root')], [c, a]);
		assert.equal(b.parentNode, null);
		assert.equal(state.open, 2);
	}
});
