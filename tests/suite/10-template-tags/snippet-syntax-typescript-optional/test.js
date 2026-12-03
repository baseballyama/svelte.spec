import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.type-parameters', 'snippet.params.defaults'],
	description: 'With lang="ts", optional parameters (c?: T), annotated destructuring and annotated parameters with defaults are accepted and the annotations have no effect (ported from runtime-runes/snippet-typescript)',
	kind: 'runtime',
	html: '<p>1 2 3 4 5 6a</p>'
});
