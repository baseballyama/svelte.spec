import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference-async"],
	description: "With experimental.async a pending snippet of svelte:boundary may not reference a const tag of the boundary content",
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: 'const_tag_invalid_reference' }
});
