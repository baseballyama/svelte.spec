import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "@namespace and namespace prefixes inside :global(...) (ported from the reference test css/supports-namespace)",
	kind: 'compile',
	warnings: []
});
