import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.rest-props'],
	description: '$$restProps excludes the names of declared props (by their exported name) and of exports',
	kind: 'runtime',
	html: '<p>1 local,other</p>'
});
