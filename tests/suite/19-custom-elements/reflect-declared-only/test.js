import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.declared-only"],
	description: "A prop listed in the props configuration but not declared individually is not reflected, even with reflect: true (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-declared-only');
		el.x = 'a';
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>a why</p>');
		assert.equal(el.hasAttribute('x'), false);
		assert.equal(el.getAttribute('y'), 'why');
		el.x = 'b';
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>b why</p>');
		assert.equal(el.hasAttribute('x'), false);
		el.remove();
	}
});
