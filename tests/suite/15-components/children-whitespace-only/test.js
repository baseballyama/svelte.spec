import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-absent'],
	description: 'Content consisting only of white space or comments does not produce a children prop',
	kind: 'runtime',
	html: '<div>undefined</div><div>undefined</div><div>undefined</div>'
});
