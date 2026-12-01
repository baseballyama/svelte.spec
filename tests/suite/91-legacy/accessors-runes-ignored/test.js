import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.runes'],
	description: 'The accessors compile option has no effect in runes mode (it is warned about as deprecated)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { accessors: true },
	warnings: ['options_deprecated_accessors'],
	html: '<p>1</p>',
	test({ assert, instance }) {
		assert.equal('value' in instance, false);
	}
});
