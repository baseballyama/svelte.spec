import { defineTest } from '#harness';
const steps = [{"action":{"resolve":["0:0",1000]},"dom":null,"runs":"[[1,0]]"},{"action":{"resolve":["1:0",2000]},"dom":"0 0 1000 2000","runs":"[]"},{"action":{"update":[[1,1]]},"dom":"0 0 1000 2000","runs":"[[0,1],[1,1]]"},{"action":{"update":[[0,10]]},"dom":"0 0 1000 2000","runs":"[[0,1],[1,1],[1,10]]"},{"action":{"resolve":["1:1",2001]},"dom":"0 0 1000 2000","runs":"[[0,1],[1,10]]"},{"action":{"resolve":["1:10",2010]},"dom":"10 0 1000 2010","runs":"[[0,1],[1,11]]"},{"action":{"resolve":["0:1",1001]},"dom":"10 0 1000 2010","runs":"[[1,11]]"},{"action":{"resolve":["1:11",2011]},"dom":"10 1 1001 2011","runs":"[]"},{"action":{"none":1},"dom":"10 1 1001 2011","runs":"[]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_m2; const obs = [];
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
