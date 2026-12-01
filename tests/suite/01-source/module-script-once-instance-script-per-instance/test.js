import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module-script.once', 'source.instance-script.per-instance', 'source.module-script.scope'],
	description: 'The module script runs once per module evaluation; the instance script runs once per instance (module state is shared between modes, so only relative values are checked)',
	kind: 'runtime',

	test({ target, assert }) {
		const ids = [...target.querySelectorAll('p')].map((p) => Number(p.textContent));
		assert.equal(ids.length, 3);
		assert.deepEqual(ids, [ids[0], ids[0] + 1, ids[0] + 2]);
	},

	testServer({ html, assert }) {
		const ids = [...html.matchAll(/<p>(\d+)<\/p>/g)].map((m) => Number(m[1]));
		assert.equal(ids.length, 3);
		assert.deepEqual(ids, [ids[0], ids[0] + 1, ids[0] + 2]);
	}
});
