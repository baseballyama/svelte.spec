import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped","scope.each"],
	description: "The collection expression is evaluated outside the each scope, so $items there subscribes to the top-level store even if the context is named items",
	kind: 'compile',
});
