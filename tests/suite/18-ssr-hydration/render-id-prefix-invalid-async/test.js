import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix-invalid'],
	description: 'An idPrefix containing -- makes an awaited render fail with invalid_id_prefix',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'invalid_id_prefix',
	async testServer({ module }) {
		await module.async_body();
	}
});
