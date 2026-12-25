import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.accept', 'css.syntax.nth'],
	description: 'An+B expressions with a negative coefficient or integer and with an upper-case N are accepted, as CSS Syntax defines them',
	kind: 'compile',
	warnings: []
});
