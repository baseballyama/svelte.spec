import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-open"],
	description: "[open] might match a details element without an open attribute (ported from the reference test css/attribute-selector-details-open)",
	kind: 'compile',
	warnings: []
});
