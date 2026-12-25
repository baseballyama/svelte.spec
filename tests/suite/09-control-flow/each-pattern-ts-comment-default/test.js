import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.pattern.comments', 'notation.external.each-expression.hidden-suffix'],
	description: 'In a TypeScript component, the context pattern of an each block can have a default value and a comment before it',
	kind: 'runtime',
	html: '<p>1</p><p>2</p>'
});
