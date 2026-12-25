import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.expression-tag.stringify', 'markup.expression-tag.static', 'markup.expression-tag.server'],
	description: 'An expression tag that reads a constant declared by a destructuring pattern renders the value bound to it, not the value of the whole initializer',
	kind: 'runtime',
	html: '<p>x</p><p>2</p>'
});
