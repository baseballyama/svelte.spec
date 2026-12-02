import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.destructuring'],
	description: 'In an array destructuring export let, each identifier (including a rest element) is a prop whose default is the destructured value',
	kind: 'runtime',
	html: '<p>1 [2,3]</p><p>a ["b"]</p>'
});
