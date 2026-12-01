import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.omitted'],
	description: 'Bindings that are not rendered on the server (clientWidth, focused, this) are omitted on a select that also has bind:value',
	kind: 'ssr',
	html: '<select><option selected>a</option><option>b</option></select>'
});
