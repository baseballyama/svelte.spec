import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.omitted'],
	description: 'Bindings that are not rendered on the server (clientWidth, focused, this) are omitted on a select that also has bind:value (proposed expected failure: the reference renders them as attributes clientwidth, focused and this)',
	kind: 'ssr',
	html: '<select><option selected>a</option><option>b</option></select>'
});
