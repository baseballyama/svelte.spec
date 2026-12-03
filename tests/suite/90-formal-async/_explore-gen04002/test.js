import { defineTest } from '#harness';
const steps = [{"action":{"resolve":["1:0",2000]},"dom":null,"runs":"[[0,0],[2,5]]"},{"action":{"resolve":["2:5",3005]},"dom":null,"runs":"[[0,0]]"},{"action":{"update":[[1,11]]},"dom":null,"runs":"[[0,0],[0,16],[1,33],[2,5]]"},{"action":{"update":[[0,20]]},"dom":null,"runs":"[[0,0],[0,16],[1,33],[2,5],[0,20],[1,0],[2,25]]"},{"action":{"resolve":["0:16",1016]},"dom":null,"runs":"[[0,0],[1,33],[2,5],[0,20],[1,0],[2,25]]"},{"action":{"resolve":["0:20",1020]},"dom":null,"runs":"[[0,0],[1,33],[2,5],[1,0],[2,25]]"},{"action":{"resolve":["2:25",3025]},"dom":null,"runs":"[[0,0],[1,33],[2,5],[1,0]]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_gen04002; const obs = [];
		const check = async (expected, label, runs) => { await tick(); await tick(); const [p] = target.querySelectorAll('p');
			const sv = p?.textContent ?? null; obs.push((sv === expected ? '   ' : '!! ') + label + ' | ' + logs.splice(0).join(',') + ' | svelte=' + sv + ' model=' + expected + ' modelruns=' + runs); };
		await check(null, 'mount', "[[0,0],[1,0],[2,5]]");
		for (const [n, { action, dom, runs }] of steps.entries()) {
			if (action.update) api.update(action.update); else if (action.fork) api.fork(...action.fork); else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard); else if (action.resolve) api.resolve(...action.resolve);
			await check(dom, 'step ' + n + ': ' + JSON.stringify(action), runs);
		}
		assert.deepEqual(obs, []);
	}
});
