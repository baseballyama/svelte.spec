import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.unused'],
	description: 'A prop referenced only in the template, only in a reactive statement or only by a directive shorthand is not warned about',
	kind: 'compile',
	warnings: []
});
