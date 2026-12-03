import { defineTest } from '#harness';
export default defineTest({
	spec: ['async.batch.atomic'],
	description: 'explore',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		await tick();
		const [bx, by] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const obs = [];
		const P = globalThis.__pending;
		const snap = (l) => obs.push(l + ': ' + p.textContent + ' | pending ' + P.map((q) => q.key).join(',') + ' | log ' + logs.splice(0).join(','));
		snap('init');
		bx.click(); await tick(); snap('after x');
		by.click(); await tick(); snap('after y');
		const last = P.pop(); last.go(); await tick(); await tick(); snap('resolved ' + last.key);
		while (P.length) { const q = P.shift(); q.go(); await tick(); await tick(); snap('resolved ' + q.key); }
		assert.deepEqual(obs, []);
	}
});
