import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation', 'lib.reactivity.map.get-absent', 'lib.reactivity.map.get-present'],
	description: 'A derived that misses a SvelteMap cache and fills it inside untrack does not throw; a later set of the key outside any reaction re-runs the deriveds that read it (client only: on the server the promise is never replaced during rendering; ported from runtime-runes/derived-map)',
	kind: 'runtime',
	modes: ['client'],
	html: 'Loading',

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '1');
	}
});
