import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope', 'ce.class.shadow-init'],
	description:
		'The shadow object literal reads the values of a reassigned state variable and of a derived of the module script (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	test({ assert }) {
		const original = HTMLElement.prototype.attachShadow;
		const inits = [];
		HTMLElement.prototype.attachShadow = function (init) {
			inits.push({ ...init });
			return original.call(this, { mode: 'open' });
		};
		try {
			document.createElement('ce-t-config-scope-shadow-state');
			document.createElement('ce-t-config-scope-shadow-derived');
		} finally {
			HTMLElement.prototype.attachShadow = original;
		}
		assert.deepEqual(inits, [{ mode: 'closed' }, { mode: 'closed' }]);
	}
});
