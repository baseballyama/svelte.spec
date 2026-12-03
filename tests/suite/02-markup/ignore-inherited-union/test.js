import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.suppress', 'markup.ignore.not-siblings'],
	description: 'A node is covered by its own ignored codes and those inherited from enclosing nodes; a sibling only inherits',
	kind: 'compile-warning',
	warnings: ['element_invalid_self_closing_tag']
});
