import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.server"],
	description: "Server rendering evaluates deriveds, including $derived.by and destructuring forms, with the values of their dependencies",
	kind: 'runtime',
	html: '<p>4 5 2 5</p>'
});
