import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate'],
	description: 'An update that makes two keys equal throws each_key_duplicate',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'each_key_duplicate',

	test({ target, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
	}
});
