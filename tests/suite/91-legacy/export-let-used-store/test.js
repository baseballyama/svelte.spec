import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'A prop referenced only through its store subscription, or only in the script, is not unused',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
