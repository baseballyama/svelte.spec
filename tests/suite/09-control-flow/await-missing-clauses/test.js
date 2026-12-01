import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.missing-clauses', 'await.server.pending'],
	description: 'A missing clause renders nothing in the corresponding state',
	kind: 'runtime',
	html: '<button>settle</button><p>pending</p><p></p><p></p><p></p><p></p>',

	async test({ target, assert }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		await new Promise((r) => setTimeout(r, 0));
		const ps = [...target.querySelectorAll('p')].map((p) => p.innerHTML.replace(/<!--[^]*?-->/g, ''));
		assert.deepEqual(ps, ['', 'v', '', 'e', 'e']);
	}
});
