import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.server"],
	description: "On the server, state fields hold the assigned values and are rendered",
	kind: 'ssr',
	html: '<p>box! 2 s</p>'
});
