import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.lang-any-script'],
	description: 'lang="ts" on the instance script enables TypeScript in a module script without lang: its annotations and as expressions are erased',
	kind: 'runtime',
	compileOptions: { runes: true },
	warnings: [],
	html: '<p>1 2 3</p>'
});
