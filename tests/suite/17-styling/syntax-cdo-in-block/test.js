import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.cdo-cdc","css.syntax.expected-identifier"],
	description: "<!-- inside a block is not a separator: it begins a nested rule whose selector is not an identifier",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
