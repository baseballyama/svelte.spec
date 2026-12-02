import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.csp-invalid'],
	description: 'invalid_csp depends on the truthiness of hash and nonce, not on their types: a falsy hash (0, empty string, null) or a falsy nonce (empty string, undefined) with the other one set is accepted, and a truthy non-boolean hash with a nonce throws from the call to render',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_csp',
	testServer({ module, assert }) {
		for (const csp of [{ hash: 0, nonce: 'n' }, { hash: '', nonce: 'n' }, { hash: null, nonce: 'n' }, { hash: 1, nonce: '' }, { hash: 'yes', nonce: undefined }, {}]) {
			assert.equal(module.call(csp), 'ok', JSON.stringify(csp));
		}
		const r = module.call({ hash: 1, nonce: 'n' });
		assert.notEqual(r, 'ok');
		throw r;
	}
});
