import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props-scope', 'snippet.export.valid'],
	description: 'A snippet parameter named $$props shadows the instance binding, so the snippet stays exportable',
	kind: 'compile'
});
