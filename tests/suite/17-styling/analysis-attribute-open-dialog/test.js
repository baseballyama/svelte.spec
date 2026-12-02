import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-open"],
	description: "[open] might match a dialog element without an open attribute (ported from the reference test css/attribute-selector-dialog-open)",
	kind: 'compile',
	warnings: []
});
