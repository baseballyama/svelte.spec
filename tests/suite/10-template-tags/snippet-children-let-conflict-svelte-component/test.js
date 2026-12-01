import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.let-conflict"],
	description: "A let: directive on svelte:component whose content has a children snippet is rejected",
	kind: "compile-error",
	error: {"code":"let_directive_snippet_conflict"}
});
