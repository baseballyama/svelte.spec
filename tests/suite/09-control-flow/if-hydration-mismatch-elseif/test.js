import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.hydrate.mismatch'],
	description: 'When hydration selects another else-if branch than the server, or a branch where the server rendered nothing, or nothing where the server rendered a branch, the block ends up as rendered by the client',
	kind: 'runtime',
	html: '<p><u>client</u></p><p><b>client only</b></p><p></p>',
	ssrHtml: '<p><b>server</b></p><p></p><p><b>server only</b></p>'
});
