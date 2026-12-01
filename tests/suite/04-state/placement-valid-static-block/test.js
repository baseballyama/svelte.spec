import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.valid"],
	description: "A $state declaration inside a class static block is accepted and works there",
	kind: 'runtime',
	html: '<p>4</p>'
});
