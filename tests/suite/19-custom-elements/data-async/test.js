import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.hydration'],
	description: 'Ported from runtime-runes/async-custom-element-attribute: with experimental.async, awaited attribute values are assigned through the setters of a defined custom element (client and hydrate: the server has no registry)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const el = target.querySelector('ce-t-data-async');
		assert.htmlEqual(el.innerHTML, 'Hello foobar!');
	}
});
