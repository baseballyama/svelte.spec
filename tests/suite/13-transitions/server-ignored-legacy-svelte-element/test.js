import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.server'],
	description: 'In legacy mode and development mode, server rendering ignores transition and animate directives on svelte:element, including function references and parameters that would throw or are not defined',
	kind: 'ssr',
	compileOptions: { dev: true },
	html: '<section><p></p><li>1</li><li>2</li></section>'
});
