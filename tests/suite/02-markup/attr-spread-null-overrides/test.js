import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.merge', 'attr.runtime.nullish-removed', 'attr.server.nullish'],
	description: 'A later spread property that is null or undefined removes an earlier attribute of the same name; null, undefined and false attributes on an element with a spread are omitted',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<input> <div></div> <div></div> <input>'
});
