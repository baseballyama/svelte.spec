import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing"],
	description: "snippet_shadowing_prop applies to a component with a dotted name",
	kind: 'compile-error',
	error: { code: 'snippet_shadowing_prop' }
});
