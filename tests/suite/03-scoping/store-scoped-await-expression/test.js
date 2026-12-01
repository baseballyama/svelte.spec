import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped","scope.await"],
	description: "Near miss: the awaited expression is outside the then scope, so $p there subscribes to the top-level store",
	kind: 'compile',
});
