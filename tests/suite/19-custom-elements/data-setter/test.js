import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.setter"],
	description: "A defined custom element with a setter named like the attribute receives the value unchanged through that setter (client only: the server has no registry)",
	kind: 'runtime',
	modes: ['client'],
	html: '<ce-t-data-setter></ce-t-data-setter>',

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-setter');
		assert.deepEqual(el.calls, [5]);
		assert.equal(el.hasAttribute('foo'), false);
	}
});
