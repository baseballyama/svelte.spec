import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.referenced-locally"],
	description: "Reading a derived inside a closure, another derived or the template does not warn",
	kind: 'compile',
	warnings: []
});
