import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.server.value", "state.server.mutation-before-render"],
	description: "Changes made by the script before the template is rendered are visible in the server output",
	kind: 'ssr',
	html: '<p>2 1,2</p>'
});
