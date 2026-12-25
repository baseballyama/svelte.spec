import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks', 'reactivity.inv.no-lost-updates'],
	description: 'A teardown that evaluates a derived while a block effect runs does not remove the dependency of the block on its collection: the list keeps following it (reduced from the Svelte test nested-untracked-derived-read)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [toggle] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '123');
		for (const expected of ['23', '123', '23', '123']) {
			flushSync(() => toggle.click());
			assert.equal(output.textContent, expected);
		}
	}
});
