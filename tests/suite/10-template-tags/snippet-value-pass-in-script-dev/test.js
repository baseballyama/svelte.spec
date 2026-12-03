import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.value.function', 'snippet.value.direct-call'],
	description: 'In development mode, passing a snippet to a function from the instance script (without calling it) does not throw (ported from runtime-runes/snippet-access-in-script)',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>function var</p>'
});
