import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread', 'ce.data.hydration'],
	description: 'Ported from runtime-runes/hydration-custom-element-error-boundary: a spread value assigned to the setter of a defined custom element during hydration, which throws, is handled by the enclosing boundary (hydrate only: the setter runs only on the client, and the server output is the input of hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: setter error</p><p>after</p>');
	}
});
