import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix-invalid'],
	description: 'An idPrefix containing -- makes a synchronously read render fail with invalid_id_prefix; a single hyphen is allowed',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_id_prefix',
	testServer({ module, assert }) {
		const t = document.createElement('template');
		t.innerHTML = module.valid_body();
		assert.ok(t.content.querySelector('p').id.startsWith('my-app'));
		module.sync_body();
	}
});
