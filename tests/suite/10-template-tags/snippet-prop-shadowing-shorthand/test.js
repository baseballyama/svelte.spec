import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing"],
	description: "A snippet prop with the same name as a shorthand attribute is rejected",
	kind: "compile-error",
	error: {"code":"snippet_shadowing_prop"}
});
