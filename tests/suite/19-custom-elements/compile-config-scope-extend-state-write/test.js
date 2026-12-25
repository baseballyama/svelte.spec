import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope'],
	description:
		'A function in the extend expression that assigns a state variable of the module script updates the template that reads it (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-config-scope-extend-state-write');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>1</p>');
		el.increment();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>2</p>');
		el.remove();
	}
});
