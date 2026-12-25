import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.each-expression.no-as-parentheses', 'notation.external.each-expression.no-as'],
	description:
		'Parentheses around the collection before as, and around a part of the collection, are accepted',
	kind: 'runtime',
	html: '<p>1</p><b>x</b><b>x</b><i>0</i>'
});
