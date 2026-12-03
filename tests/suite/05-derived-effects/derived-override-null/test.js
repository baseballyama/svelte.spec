import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override', 'derived.server.override'],
	description: 'Assigning null to a derived sets its value to null, on the client and on the server',
	kind: 'runtime',
	html: '<p>null</p>'
});
