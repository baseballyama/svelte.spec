import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.attribute-name"],
	description: "A reflected prop is written to its configured attribute, not to an attribute with its own name (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-attr-name');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('foo-bar'), 'x');
		assert.equal(el.hasAttribute('foobar'), false);
		el.fooBar = 'y';
		flushSync();
		assert.equal(el.getAttribute('foo-bar'), 'y');
		el.remove();
	}
});
