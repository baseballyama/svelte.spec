import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.construct.svelte-element', 'renderer.tree.elements'],
	description: 'An autofocus attribute on an element named input (regular or created by svelte:element) gets no DOM focus handling: focus is never called on the element, also after the next microtask; value reaches the renderer as an attribute, and the element is recreated with it when this changes. The values passed for value and autofocus, and whether a valueless autofocus is present, are implementation-defined and not checked (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		await Promise.resolve();
		await tick();
		const [dynamic, plain] = R.findAll(root, 'input');
		assert.ok(dynamic && plain);
		assert.equal(r.hasAttribute(dynamic, 'value'), true);
		assert.equal(r.hasAttribute(plain, 'value'), true);
		instance.change();
		flushSync();
		await Promise.resolve();
		await tick();
		const field = R.find(root, 'field');
		assert.ok(field);
		assert.notEqual(field, dynamic);
		assert.equal(r.hasAttribute(field, 'value'), true);
		assert.deepEqual(R.findAll(root, 'input'), [plain]);
		assert.deepEqual(logs, []);
		assert.equal(document.activeElement, document.body);
	}
});
