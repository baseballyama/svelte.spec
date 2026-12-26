import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet","store.sub.runes-false"],
	description: "With runes: false, $state in the template is a store subscription, and the store name resolves to a snippet",
	kind: "compile-error",
	error: {"code":"store_invalid_scoped_subscription"},
	compileOptions: {"runes":false}
});
