import { defineTest } from '#harness';
import { layerNames } from './layers.js';

export default defineTest({
	spec: ['css.scope.at-rules-other'],
	description: 'An empty @layer block in a rule declares its layer, so it is kept and the layers keep their order',
	kind: 'runtime',

	test({ assert, document }) {
		assert.deepEqual(layerNames(document), ['second', 'first']);
	}
});
