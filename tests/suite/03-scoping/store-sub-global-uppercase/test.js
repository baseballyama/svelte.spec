import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "A store subscription whose store name is undeclared and starts with an uppercase letter subscribes to a global",
	kind: 'runtime',
	html: "<p>global</p>"
});
