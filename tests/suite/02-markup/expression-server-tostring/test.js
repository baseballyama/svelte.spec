import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.expression-tag.stringify', 'markup.expression-tag.server'],
	description: 'Text runs convert values with ToString (the String hint) on the client and on the server',
	kind: 'runtime',
	html: '<p>S</p><p>aS</p><p>SS</p>'
});
