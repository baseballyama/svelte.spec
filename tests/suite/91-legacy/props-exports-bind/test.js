import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports-bind'],
	description: 'In legacy mode the parent can bind: to an export of the child to read its value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>42</p>'
});
