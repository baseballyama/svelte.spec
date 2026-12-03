import { defineTest } from '#harness';
export default defineTest({
	spec: ['async.fork.discard'],
	description: 'explore',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		await tick();
		const [bf, bd, bc, bi] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const obs = [];
		const P = globalThis.__pending;
		const snap = (l) => obs.push(l + ': ' + p.textContent + ' | pending ' + P.map((q) => q.key).join(',') + ' | log ' + logs.splice(0).join(','));
		snap('init');
		bf.click(); await tick(); snap('after fork');
		bi.click(); await tick(); snap('after inc');
		P.find(q => q.key === '1').go(); await tick(); await tick(); snap('resolved 1');
		bc.click(); await tick(); snap('after commit');
		P.find(q => q.key === '5').go(); await tick(); await tick(); snap('resolved 5');
		assert.deepEqual(obs, []);
	}
});
