import { make, observed, view, mount, unmount, checkReads } from './record.js';

export const renderer = observed(make());
export const handler = () => {};

const tree = (target) => view(target, (node, name, kids) => [name, Object.entries(node.attributes).sort(), node.listeners, kids()]);

/** Mounts, updates and unmounts content with the renderer, which has neither `embed` nor `host`. */
export function run(assert, flushSync, Component, set, steps, listed) {
	assert.equal('embed' in renderer || 'host' in renderer, false);
	const target = renderer.createFragment();
	const app = mount(Component, { target, renderer });
	for (const { values, last, tree: expected } of steps) {
		if (values) set(values);
		if (last) unmount(app);
		flushSync();
		assert.deepEqual(tree(target), expected, last ? 'after unmount' : values ? 'after ' + JSON.stringify(values) : 'after mount');
	}
	checkReads(assert, listed);
}
