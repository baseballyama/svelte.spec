import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.only-if-pending'],
	description: 'On the client, a boundary whose content has no pending async work when it is created shows its content immediately, not the pending snippet (client only: the server always renders the pending snippet)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<p>content</p>'
});
