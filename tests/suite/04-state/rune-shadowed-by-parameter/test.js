import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.shadowed"],
	description: "A function parameter named $state shadows the rune and is an ordinary identifier",
	kind: 'runtime',
	html: '<p>42 1</p>'
});
