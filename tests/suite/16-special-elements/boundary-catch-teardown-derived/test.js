import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.effect', 'reactivity.error.teardown'],
	description: 'An exception thrown by a derived read in an effect teardown, when the effect is destroyed, is handled by the enclosing boundary (client only: needs events)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, flushSync, tick, assert }) {
		const [breakIt, unmount] = target.querySelectorAll('button');
		breakIt.click();
		flushSync();
		unmount.click();
		flushSync();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>caught</p>');
	}
});
