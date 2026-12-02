import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope'],
	description: 'Bindings of the instance script that are not imports are not in scope of the extend expression (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		assert.equal(globalThis.__ce_t_scope_seen, 'undefined');
		delete globalThis.__ce_t_scope_seen;
	}
});
