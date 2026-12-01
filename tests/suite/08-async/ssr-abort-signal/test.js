import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.abort-signal'],
	description: 'During server rendering getAbortSignal() does not throw outside a reaction; it returns a signal that is not aborted while rendering and is aborted once the render has finished',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>ready false</p>',

	testServer({ assert }) {
		const signal = globalThis.__async_ssr_abort_signal;
		delete globalThis.__async_ssr_abort_signal;
		assert.equal(signal.aborted, true);
	}
});
