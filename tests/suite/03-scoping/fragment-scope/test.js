import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.fragment","scope.shadowing"],
	description: "A {@const} is visible in its fragment and nested fragments, shadows outer bindings, and is not visible outside",
	kind: 'runtime',
	html: "<p>inner</p><div><p>inner</p></div><p>outer</p>"
});
