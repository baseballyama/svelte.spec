import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.server"],
	description: "On the server, $state.eager(e) renders the value of e",
	kind: 'ssr',
	html: '<p title="3">3 6</p>'
});
