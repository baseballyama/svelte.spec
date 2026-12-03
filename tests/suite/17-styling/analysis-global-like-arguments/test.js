import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.global-arguments', 'css.unused.in-is'],
	description: 'Complex selectors in the arguments of a global or global-like relative selector (:root, :host, or a bare :global that starts a global block), at any depth, are used and not reported, whatever the elements of the component',
	kind: 'compile',
	warnings: []
});
