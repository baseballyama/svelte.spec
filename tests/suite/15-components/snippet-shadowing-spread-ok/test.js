import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.snippet-shadowing', 'component.props.order'],
	description: 'Near miss: a snippet block may share its name with a property of a spread; the snippet, which comes after the attributes, wins',
	kind: 'runtime',
	html: '<div>snippet</div><div>snippet</div>'
});
