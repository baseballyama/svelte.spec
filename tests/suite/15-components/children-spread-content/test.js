import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children', 'component.props.children-attribute', 'component.props.order'],
	description: 'The children snippet made from the content overrides a children property of a spread attribute; with an attribute named children, no snippet is made and the last of the attribute and the spread wins',
	kind: 'runtime',
	html: '<p>function:content</p><p>string:S</p><p>string:S</p>'
});
