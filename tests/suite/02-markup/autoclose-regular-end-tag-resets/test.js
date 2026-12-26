import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.warning-end'],
	description: 'Near miss of autoclose-raw-text-end-tag: the end tag of a b element clears lastAutoClosed (HandleEndTag, step 5), so closing the span by </p> gives a second element_implicitly_closed',
	kind: 'compile-warning',
	warnings: ['element_implicitly_closed', 'element_implicitly_closed', 'node_invalid_placement_ssr', 'node_invalid_placement_ssr']
});
