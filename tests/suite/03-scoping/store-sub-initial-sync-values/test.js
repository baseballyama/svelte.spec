import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.initial-sync-values"],
	description: "Values passed synchronously during the first subscribe inside a derived are written without notification: no error, and the last value wins",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<p>Hello</p>"
});
