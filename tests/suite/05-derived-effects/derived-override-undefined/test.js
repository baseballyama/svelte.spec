import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.server"],
	description: "Assigning undefined to a derived sets its value to undefined, on the client and on the server",
	kind: 'runtime',
	html: '<p>undefined</p>'
});
