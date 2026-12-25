import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.expression-tag.stringify', 'markup.expression-tag.server', 'markup.expression-tag.static'],
	description: 'The sign of a negative zero in a constant expression is kept when the expression is evaluated',
	kind: 'runtime',
	html: `
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>-Infinity</p>
		<p>Infinity</p>
	`
});
