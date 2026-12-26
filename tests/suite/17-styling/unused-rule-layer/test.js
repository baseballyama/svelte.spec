import { defineTest } from '#harness';
import { layerNames } from './layers.js';

export default defineTest({
	spec: ['css.scope.at-rules-other', 'css.scope.unused'],
	description: 'A rule without a used selector is removed together with the at-rules in its block, so a @layer block in it declares no layer',
	kind: 'runtime',
	warnings: ['css_unused_selector'],

	test({ assert, document }) {
		assert.deepEqual(layerNames(document), ['first', 'second']);
	}
});
