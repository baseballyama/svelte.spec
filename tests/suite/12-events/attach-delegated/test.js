import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.delegated","event.delegate.after-native"],
	description: "onclick on a regular element is delegated: a native listener on an ancestor runs first",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['native ancestor capture', 'native ancestor', 'onclick']);
	}
});
