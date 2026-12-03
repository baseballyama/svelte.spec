import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation', 'lib.reactivity.owned.derived', 'lib.reactivity.map.getorinsertcomputed'],
	description: 'While a derived is evaluated, every writing method of an instance created outside it throws, including writes that would change nothing, and leaves the instance unchanged (getOrInsertComputed does not call its callback); instances created inside the derived, including a source created lazily by a nested derived, can be written (client only: the server variant has no deriveds that can refuse writes; same as unsafe-mutation-refused-writes, with experimental.async on; its deriveds are synchronous, so the async-reaction branch is covered by unsafe-mutation-async-derived instead)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	test({ target, assert, flushSync }) {
		const [written, local, snapshot] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		assert.htmlEqual(written.innerHTML, '');
		assert.htmlEqual(local.innerHTML, '1 1 5 https://a.com/b?c=d e=f 2');
		button.click();
		flushSync();
		assert.htmlEqual(snapshot.innerHTML, 'unchanged');
	}
});
