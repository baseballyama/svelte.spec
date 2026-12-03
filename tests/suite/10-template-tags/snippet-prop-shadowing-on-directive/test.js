import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing"],
	description: "An on: directive is not an attribute for snippet_shadowing_prop",
	kind: 'compile',
});
