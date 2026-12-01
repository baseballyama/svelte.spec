import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.destructuring'],
	description: 'In a destructuring export let, each identifier of the pattern is a prop whose default is the destructured value',
	kind: 'runtime',
	html: '<p>1 2</p><p>x y</p>'
});
