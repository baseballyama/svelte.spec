import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.open', 'bind.server.open'],
	description: 'bind:open in legacy mode opens the details element initially and assigns the open property after toggle (from the Svelte tests details-binding-initial and binding-details-open)',
	kind: 'runtime',
	compileOptions: { runes: false },
	ssrHtml: '<details open><summary>Details</summary> content</details><p>true</p>',

	async test({ target, assert, flushSync }) {
		const [details] = target.querySelectorAll('details');
		assert.equal(details.open, true);
		details.open = false;
		details.dispatchEvent(new window.Event('toggle'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'false');
	}
});
