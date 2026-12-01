import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.bind-rest"],
	description: "Binding to a property of a non-rest destructured identifier does not warn",
	kind: 'compile',
	warnings: []
});
