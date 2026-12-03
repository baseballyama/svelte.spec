import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-absent'],
	description: 'Content made only of comments, children white space, or character references that decode to children white space does not produce a children prop',
	kind: 'runtime',
	html: '<p>false</p><p>false</p><p>false</p>'
});
