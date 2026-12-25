import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.context'],
	description: 'hydratable called during a synchronous render that code of an asynchronous render started has the asynchronous render as its current render: it does not throw, and its value is the one that the asynchronous render finds under the key',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>true inner value</p>'
});
