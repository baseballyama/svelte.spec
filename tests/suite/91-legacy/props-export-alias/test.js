import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.specifier'],
	description: 'export { local as name } makes the let binding local a prop named name',
	kind: 'runtime',
	html: '<p class="big">big</p>'
});
