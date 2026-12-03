import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing"],
	description: "A snippet prop with the same name as an attribute with a text value is rejected (ported from validator/snippet-shadowing-prop)",
	kind: 'compile-error',
	error: { code: 'snippet_shadowing_prop' }
});
