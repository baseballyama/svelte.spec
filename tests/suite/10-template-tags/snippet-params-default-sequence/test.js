import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax', 'snippet.params.defaults'],
	description: 'A default value may be a parenthesized sequence expression, in any position (ported from runtime-runes/snippet-optional-arguments-defaults)',
	kind: 'runtime',
	html: '<p>013/023</p>'
});
