import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.declared-store","scope.resolution"],
	description: "Near miss: style:$color subscribes to a declared store",
	kind: 'compile',
});
