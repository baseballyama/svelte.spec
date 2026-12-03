import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define-hmr', 'ce.compile.define', 'ce.class.extend'],
	description: 'With the hmr option, a tag that is not yet defined is defined as usual, also when the extend function reads declarations of the module script: it is called once, when the module is evaluated, after those declarations (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, hmr: true },

	async test({ assert, instance }) {
		const { element, calls } = instance.info;
		assert.equal(calls.length, 1);
		assert.equal(customElements.get('ce-t-define-hmr-extend-module'), element);
		assert.ok(element.prototype instanceof calls[0]);

		const el = document.createElement('ce-t-define-hmr-extend-module');
		el.name = 'world';
		assert.equal(el.greet(), 'hello world');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>world</p>');
		el.remove();
	}
});
