import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.order', 'component.props.spread'],
	description: 'A later attribute or spread attribute overrides a property of a spread object whose properties are not configurable (a frozen object)',
	kind: 'runtime',
	html: '<p>attribute</p><p>spread</p>'
});
