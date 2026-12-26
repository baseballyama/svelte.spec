import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.invalid-default', 'snippet.props.children-whitespace', 'snippet.props.children-attribute'],
	description: 'A let: directive on a component element gives a children prop only if the element has content and no attribute children',
	kind: 'runtime',
	html: '<p>undefined</p><p>undefined</p><p>undefined</p><p>attribute</p><p>function</p>'
});
