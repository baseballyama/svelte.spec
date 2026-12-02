import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.declare'],
	description: 'A declared prop whose name contains non-ASCII identifier characters takes its value from the property of that name',
	kind: 'runtime',
	html: '<p>crème 1</p>'
});
