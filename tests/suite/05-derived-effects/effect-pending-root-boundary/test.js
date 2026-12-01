import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pending"],
	description: "$effect.pending() is 0 when nothing is pending in the root boundary of a mounted component, on the client and on the server",
	kind: 'runtime',
	html: '<p>0 0 1</p>'
});
