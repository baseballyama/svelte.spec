import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.hydrate.mismatch'],
	description: 'When hydration selects a different branch than the server rendered, the server content of the block is replaced by the client branch ($effect.tracking() is true in a template effect and false on the server)',
	kind: 'runtime',
	html: '<output><b>client</b></output>',
	ssrHtml: '<output><i>server</i></output>'
});
