import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.remove"],
	description: "A reflected prop whose value is null removes the attribute (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-remove');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('a'), 'x');
		assert.equal(el.getAttribute('n'), '1');
		el.a = null;
		el.n = null;
		flushSync();
		assert.equal(el.hasAttribute('a'), false);
		assert.equal(el.hasAttribute('n'), false);
		el.remove();
	}
});
