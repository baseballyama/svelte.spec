import { defineTest } from '#harness';
const steps = [{"action":{"update":[[2,12],[1,11]]},"dom":null,"runs":"[[0,0],[1,0],[0,12],[1,24]]"},{"action":{"resolve":["0:12",1012]},"dom":null,"runs":"[[0,0],[1,0],[1,24]]"},{"action":{"update":[[1,31]]},"dom":null,"runs":"[[0,0],[1,0],[1,24],[0,12],[1,24]]"},{"action":{"resolve":["1:24",2024]},"dom":"1012 2024 0 12 11","runs":"[[0,12]]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_vgen03024; const obs = [];
		const check = async (expected, label, runs) => { await tick(); await tick(); const [p] = target.querySelectorAll('p');
			const sv = p?.textContent ?? null; obs.push((sv === expected ? '   ' : '!! ') + label + ' | ' + logs.splice(0).join(',') + ' | svelte=' + sv + ' model=' + expected + ' modelruns=' + runs); };
		await check(null, 'mount', "[[0,0],[1,0]]");
		for (const [n, { action, dom, runs }] of steps.entries()) {
			if (action.update) api.update(action.update); else if (action.fork) api.fork(...action.fork); else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard); else if (action.resolve) api.resolve(...action.resolve);
			await check(dom, 'step ' + n + ': ' + JSON.stringify(action), runs);
		}
		assert.deepEqual(obs, []);
	}
});
