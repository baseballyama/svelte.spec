import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unresolved'],
	description: 'A promise inside the fulfillment value of a hydratable promise counts as contained in the value once the outer promise is fulfilled: one unresolved_hydratable for a pending promise that will give another pending promise, and one for the pending promise that a fulfilled promise has given',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>object</p> <p>content</p>',
	runtimeWarnings: ['unresolved_hydratable', 'unresolved_hydratable']
});
