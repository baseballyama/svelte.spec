import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.accept'],
	description: 'A comment that the content of the style element leaves open and that text after the end tag closes: the lookahead of a block item reads past the end tag, so the component is accepted',
	kind: 'compile'
});
