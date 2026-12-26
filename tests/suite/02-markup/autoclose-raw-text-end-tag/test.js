import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.warning-end'],
	description: 'The end tag of a textarea is read with the element and is not handled by HandleEndTag: it does not clear lastAutoClosed, so </p>, which names the element most recently closed by a start tag, closes the span without a second element_implicitly_closed (the nested p and the div also give the placement warnings)',
	kind: 'compile-warning',
	warnings: ['element_implicitly_closed', 'node_invalid_placement_ssr', 'node_invalid_placement_ssr']
});
