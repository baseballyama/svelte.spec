import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.names'],
	description: 'Attribute names are used as prop names verbatim: case is preserved and names like class, style, data-x and aria-label have no special meaning',
	kind: 'runtime',
	html: '<p>[fooBar=1][data-x=2][aria-label=3][class=4][style=5][$weird=6]</p>'
});
