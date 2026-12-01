import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.initial"],
	description: "The fallback value of a reflected prop is written to its attribute when the instance is created (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-initial');
		el.setAttribute('b', 'given');
		document.body.append(el);
		assert.equal(el.getAttribute('a'), null);
		await Promise.resolve();
		assert.equal(el.getAttribute('a'), 'fallback');
		assert.equal(el.getAttribute('b'), 'given');
		el.remove();
	}
});
