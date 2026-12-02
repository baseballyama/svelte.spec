import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.no-implementation-warnings'],
	description: 'No compile warning is reported for a component for which this document requires none, whatever its code (reference level only)',
	kind: 'compile',
	level: 'reference',
	warnings: []
});
