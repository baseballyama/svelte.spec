import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'An exported var that the script declares again and nothing references causes export_let_unused',
	kind: 'compile-warning',
	warnings: ['export_let_unused']
});
