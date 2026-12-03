import { defineTest } from '#harness';
const steps = [{"action":{"update":[[1,21],[0,10]]},"dom":null,"runs":"[[0,0],[0,21]]"},{"action":{"update":[[1,31]]},"dom":null,"runs":"[[0,0],[0,21],[0,31]]"},{"action":{"update":[[0,30]]},"dom":null,"runs":"[[0,0],[0,21],[0,31],[0,21]]"},{"action":{"resolve":["0:31",1031]},"dom":"31 10 1031 0 4","runs":"[[0,31]]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_vgen03021; const obs = [];
		const check = async (expected, label, runs) => { await tick(); await tick(); const [p] = target.querySelectorAll('p');
			const sv = p?.textContent ?? null; obs.push((sv === expected ? '   ' : '!! ') + label + ' | ' + logs.splice(0).join(',') + ' | svelte=' + sv + ' model=' + expected + ' modelruns=' + runs); };
		await check(null, 'mount', "[[0,0]]");
		for (const [n, { action, dom, runs }] of steps.entries()) {
			if (action.update) api.update(action.update); else if (action.fork) api.fork(...action.fork); else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard); else if (action.resolve) api.resolve(...action.resolve);
			await check(dom, 'step ' + n + ': ' + JSON.stringify(action), runs);
		}
		assert.deepEqual(obs, []);
	}
});
