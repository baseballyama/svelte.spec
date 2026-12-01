import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing"],
	description: "Spread attributes are not considered by snippet_shadowing_prop",
	kind: "compile",
	warnings: []
});
