import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped","scope.each"],
	description: "Near miss: the {:else} branch is outside the each scope, so $items there subscribes to the top-level store",
	kind: 'compile',
});
