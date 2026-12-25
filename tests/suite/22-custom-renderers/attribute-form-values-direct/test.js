import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.attr.value-as-is', 'renderer.attr.nullish'],
	description: 'The values of value, checked, selected, defaultValue and defaultChecked written directly, and of defaultValue and defaultChecked in a spread, are passed to setAttribute as they are, and the attributes are removed when they become null or undefined (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const elements = root.children.filter((n) => n.type === 'element');
		const names = ['value', 'checked', 'selected', 'defaultValue', 'defaultChecked', 'defaultValue', 'defaultChecked'];
		const attributes = () => elements.map((el) => el.attributes);
		const all = (v) => names.map((name) => ({ [name]: v }));
		assert.deepEqual(attributes(), all(true));
		for (const v of [false, 0, '', 'hello', null, true, undefined]) {
			instance.set(v);
			flushSync();
			assert.deepEqual(attributes(), v == null ? names.map(() => ({})) : all(v), String(v));
		}
	}
});
