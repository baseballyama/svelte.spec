import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.null', 'ce.compile.no-element'],
	description: 'customElement={null} without the compile option leaves the component an ordinary component without an element property',
	kind: 'runtime',
	html: '<p>child</p>',
	warnings: ['options_missing_custom_element'],

	test({ assert, instance }) {
		assert.equal(instance.element, undefined);
	}
});
