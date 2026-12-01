import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.omitted'],
	description: 'Bindings that are not rendered on the server are omitted on a select without bind:value',
	kind: 'ssr',
	html: '<select><option>a</option></select>'
});
