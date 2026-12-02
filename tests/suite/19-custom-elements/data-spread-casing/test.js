import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread', 'ce.data.server-spread-case'],
	description: 'Ported from runtime-runes/attribute-spread-casing: on an undefined custom element, spread properties named like a boolean attribute are set as attributes converted to Strings, with the name in its source case; the server keeps the case, so readonly is a boolean attribute there and readOnly is not',
	kind: 'runtime',
	html: '<ce-t-spread-casing readonly="false"></ce-t-spread-casing><ce-t-spread-casing readonly="false"></ce-t-spread-casing>',
	ssrHtml: '<ce-t-spread-casing></ce-t-spread-casing><ce-t-spread-casing readOnly="false"></ce-t-spread-casing>'
});
