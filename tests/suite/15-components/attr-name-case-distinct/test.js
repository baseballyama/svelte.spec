import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.duplicate', 'component.props.names'],
	description: 'Attribute names that differ only in case are not duplicates on a component element; both are passed as distinct props',
	kind: 'runtime',
	html: '<p>[a=lower][A=upper]</p>'
});
