import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default'],
	description: 'The default value is used only when the prop is undefined: null, 0 and the empty string are kept',
	kind: 'runtime',
	html: '<p>null</p><p>default</p><p>0</p><p></p><p>default</p>'
});
