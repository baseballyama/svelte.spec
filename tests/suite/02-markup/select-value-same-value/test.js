import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.value'],
	description: 'On the client, the option whose value is SameValue to the value of the select is selected (NaN matches NaN, -0 does not match 0), comparing state proxies by their underlying objects; hydration applies the client rule',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	test: ({ target, assert }) => {
		const selected = [...target.querySelectorAll('select')].map((s) => s.selectedIndex);
		assert.deepEqual(selected, [1, 1, 1]);
	}
});
