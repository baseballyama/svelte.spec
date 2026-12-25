import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children', 'component.props.children-absent'],
	description: 'With preserveComments, a comment in the content of a component element is content and gives a children prop; white space alone does not',
	kind: 'runtime',
	compileOptions: { preserveComments: true },
	html: '<i>true</i><i>true</i><i>false</i>'
});
