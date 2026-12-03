import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.set.no-effect-on-ancestors', 'context.set'],
	description: 'setContext called through a local alias applies to the instance being initialized and is not visible to a later sibling, in development mode',
	kind: 'runtime',
	compileOptions: { dev: true, runes: true },
	html: '<p>A</p><p>none</p>'
});
