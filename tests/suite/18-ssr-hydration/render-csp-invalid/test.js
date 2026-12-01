import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.csp-invalid'],
	description: 'render throws invalid_csp when csp has both hash and nonce; either one alone is accepted',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_csp',
	testServer({ module }) {
		module.call({ nonce: 'abc' });
		module.call({ hash: true });
		module.call({ hash: false, nonce: 'abc' });
		module.call({ hash: true, nonce: 'abc' });
	}
});
