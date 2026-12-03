import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.scope.hoisting', 'const.value'],
	description: 'A const tag can reference a snippet declared after it in the same fragment (ported from runtime-runes/snippet-const-same-block)',
	kind: 'runtime',
	html: '<p><b>t</b></p>'
});
