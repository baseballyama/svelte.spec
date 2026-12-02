import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.server-spread-case', 'attr.server.spread'],
	description: 'Ported from server-side-rendering/attribute-strip-svg-mathml-ce: server rendering of a spread on a custom element omits event handler names in any case, and keeps the case of the other names',
	kind: 'ssr',
	html: '<ce-t-server-events fooBar="kept"></ce-t-server-events>'
});
