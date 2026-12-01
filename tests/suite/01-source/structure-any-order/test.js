import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module-script.scope', 'source.structure.nested-script'],
	description: 'Scripts, style and markup may appear in any order; module script bindings are visible in the template',
	kind: 'runtime',
	html: '<p class="first">hello</p> <span>world</span>'
});
