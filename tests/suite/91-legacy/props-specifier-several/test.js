import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.specifier', 'legacy.props.rest-props'],
	description:
		'A binding that several declarations export is one prop, named by the last export specifier, also when it is declared with export let after the specifier; the other names are in $$restProps',
	kind: 'runtime',
	html: '<p>B {"a":"A"}</p><p>B {"a":"A","c":"C"}</p>'
});
