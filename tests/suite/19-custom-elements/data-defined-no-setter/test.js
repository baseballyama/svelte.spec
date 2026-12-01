import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter"],
	description: "A defined custom element without a matching setter gets an attribute with the String value, even for an object (client only: the server has no registry)",
	kind: 'runtime',
	modes: ['client'],
	html: '<ce-t-data-no-setter bar="[object Object]" n="2"></ce-t-data-no-setter>',

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-no-setter');
		assert.equal(Object.hasOwn(el, 'bar'), false);
	}
});
