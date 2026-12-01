import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.server.override"],
	description: "Assigning undefined to a derived sets its value to undefined, on the client and on the server (expected failure: the reference server ignores the assignment)",
	kind: 'runtime',
	html: '<p>undefined</p>'
});
