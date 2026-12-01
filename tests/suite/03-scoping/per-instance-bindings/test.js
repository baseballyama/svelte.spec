import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.per-instance"],
	description: "Instance bindings are per instance; module bindings are shared by all instances",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('p');
		assert.equal(Number(b.textContent), Number(a.textContent) + 1);
		const [x, y] = target.querySelectorAll('button');
		x.click();
		flushSync();
		assert.equal(x.textContent, '1');
		assert.equal(y.textContent, '0');
	},

	testServer({ html, assert }) {
		const ids = [...html.matchAll(/<p>(\d+)<\/p>/g)].map((m) => Number(m[1]));
		assert.equal(ids[1], ids[0] + 1);
	}
});
