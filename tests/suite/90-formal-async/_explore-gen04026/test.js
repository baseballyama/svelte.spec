import { defineTest } from '#harness';
const steps = [{"action":{"resolve":["1:0",2000]},"dom":null,"runs":"[[0,0],[2,0]]"},{"action":{"resolve":["2:0",3000]},"dom":null,"runs":"[[0,0]]"},{"action":{"update":[[1,11]]},"dom":null,"runs":"[[0,0],[0,22],[1,11],[2,11]]"},{"action":{"update":[[2,12],[0,10]]},"dom":null,"runs":"[[0,0],[0,22],[1,11],[2,11],[0,10],[1,0],[2,10]]"},{"action":{"resolve":["0:10",1010]},"dom":null,"runs":"[[0,0],[0,22],[1,11],[2,11],[1,0],[2,10]]"},{"action":{"resolve":["0:22",1022]},"dom":null,"runs":"[[0,0],[1,11],[2,11],[1,0],[2,10]]"},{"action":{"resolve":["2:10",3010]},"dom":null,"runs":"[[0,0],[1,11],[2,11],[1,0]]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_gen04026; const obs = [];
		const check = async (expected, label, runs) => { await tick(); await tick(); const [p] = target.querySelectorAll('p');
			const sv = p?.textContent ?? null; obs.push((sv === expected ? '   ' : '!! ') + label + ' | ' + logs.splice(0).join(',') + ' | svelte=' + sv + ' model=' + expected + ' modelruns=' + runs); };
		await check(null, 'mount', "[[0,0],[1,0],[2,0]]");
		for (const [n, { action, dom, runs }] of steps.entries()) {
			if (action.update) api.update(action.update); else if (action.fork) api.fork(...action.fork); else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard); else if (action.resolve) api.resolve(...action.resolve);
			await check(dom, 'step ' + n + ': ' + JSON.stringify(action), runs);
		}
		assert.deepEqual(obs, []);
	}
});
