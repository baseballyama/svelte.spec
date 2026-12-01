import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.reset","derived.server"],
	description: "A derived assigned during initialization is recomputed when a dependency is written afterwards, on the client and on the server",
	kind: 'runtime',
	html: '<p>14</p>'
});
