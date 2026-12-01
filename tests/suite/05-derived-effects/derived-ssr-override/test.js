import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.server.override","derived.override"],
	description: "Assigning to a derived during initialization is reflected in server and client output",
	kind: 'runtime',
	html: '<p>10</p>'
});
