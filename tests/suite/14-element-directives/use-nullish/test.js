import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.nullish"],
	description: "A use: directive whose action reference is undefined or null applies nothing and throws nothing",
	kind: 'runtime',
	html: '<div></div><div></div><div></div>'
});
