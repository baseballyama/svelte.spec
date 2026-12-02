import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-class-component'],
	description: 'createClassComponent honours the anchor and context options, and the instance exposes the exports of the component as accessors',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { accessors: true },
	warnings: ['options_deprecated_accessors'],
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['<span>first</span><p>L 1</p><span>last</span>', 1],
			['<span>first</span><p>L 2</p><span>last</span>', 2]
		]);
	}
});
