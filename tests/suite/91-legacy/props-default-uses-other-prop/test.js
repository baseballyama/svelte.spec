import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default'],
	description: 'The initializer of a prop may read a prop declared before it',
	kind: 'runtime',
	html: '<p>1 10</p><p>2 20</p><p>2 3</p>'
});
