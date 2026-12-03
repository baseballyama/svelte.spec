import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope', 'ce.class.shadow-init'],
	description: 'The shadow object literal can use a constant of the module script and a binding imported by the instance script; attachShadow receives the evaluated object (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const original = HTMLElement.prototype.attachShadow;
		const inits = [];
		HTMLElement.prototype.attachShadow = function (init) {
			inits.push({ ...init });
			return original.call(this, init);
		};
		let a, b;
		try {
			a = document.createElement('ce-t-config-scope-shadow-module');
			b = document.createElement('ce-t-config-scope-shadow-import');
		} finally {
			HTMLElement.prototype.attachShadow = original;
		}
		assert.deepEqual(inits, [{ mode: 'closed' }, { mode: 'closed', delegatesFocus: true }]);
		assert.equal(a.shadowRoot, null);
		assert.equal(b.shadowRoot, null);
		document.body.append(a, b);
		await Promise.resolve();
		assert.equal(a.innerHTML, '');
		assert.equal(b.innerHTML, '');
		a.remove();
		b.remove();
	}
});
