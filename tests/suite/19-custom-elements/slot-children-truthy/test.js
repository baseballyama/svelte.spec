import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.slot.children', 'ce.prop.set-before'],
	description: 'A truthy value already stored under children (a function set through the children property) is kept: the instance receives that value, not the slot snippet, although the host has a default-slot child (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const fn = () => {};
		globalThis.__ceStoredChildren = fn;
		const el = document.createElement('ce-t-slot-children-truthy');
		el.children = fn;
		el.append('text');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true</p><slot></slot>');
		assert.equal(el.children, fn);
		el.remove();
		delete globalThis.__ceStoredChildren;
	}
});
