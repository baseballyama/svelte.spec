import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.order', 'component.props.spread'],
	description: 'Attributes and spreads are applied in source order: a later attribute or spread overrides an earlier one; keys are listed in order of first appearance',
	kind: 'runtime',
	html: '<p>[a=spread][b=attr][c=spread]</p><p>[a=spread][b=spread][c=second][d=second]</p>'
});
