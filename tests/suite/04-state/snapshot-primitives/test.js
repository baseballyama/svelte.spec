import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.structured-clone"],
	description: "$state.snapshot returns primitives unchanged (the structured clone of a primitive is the same value), with no warning",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>true,true,true,true,true,true,true,true</p>'
});
