import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix-invalid'],
	description: 'An idPrefix containing -- makes a synchronously read render fail with invalid_id_prefix; a single hyphen is allowed',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_id_prefix',
	testServer({ module, assert }) {
		assert.ok(module.valid_body().includes('id="my-app'));
		module.sync_body();
	}
});
