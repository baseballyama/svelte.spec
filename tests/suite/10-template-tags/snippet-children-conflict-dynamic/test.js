import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "snippet_conflict also applies to svelte:component",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
