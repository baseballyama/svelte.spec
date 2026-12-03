import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set', 'context.get', 'context.has'],
	description: 'The context functions behave the same in legacy mode components (ported from runtime-legacy/context-api)',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>legacy true false</p>'
});
