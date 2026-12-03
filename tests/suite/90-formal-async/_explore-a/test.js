import { defineTest } from '#harness';
const steps = [{"action":{"resolve":["0:0",1000]},"dom":null,"runs":"[[1,0]]"},{"action":{"resolve":["1:0",2000]},"dom":"0 0 2000 0 0 1000","runs":"[]"},{"action":{"update":[[2,12]]},"dom":"0 0 2000 0 0 1000","runs":"[[0,12],[1,12]]"},{"action":{"update":[[0,10],[1,11]]},"dom":"11 10 2000 0 0 1000","runs":"[[0,20],[1,20]]"},{"action":{"update":[[1,21],[2,22]]},"dom":"11 10 2000 0 0 1000","runs":"[[0,20],[1,20],[0,20],[1,20]]"},{"action":{"update":[[0,20],[2,32]]},"dom":"11 10 2000 0 0 1000","runs":"[[0,20],[1,20],[0,20],[1,20],[0,40],[1,40]]"},{"action":{"update":[[0,30]]},"dom":"11 10 2000 0 0 1000","runs":"[[0,20],[1,20],[0,20],[1,20],[0,40],[1,40],[0,60],[1,60]]"},{"action":{"resolve":["0:20",1020]},"dom":"11 10 2000 0 0 1000","runs":"[[1,20],[1,20],[0,40],[1,40],[0,60],[1,60]]"},{"action":{"resolve":["0:40",1040]},"dom":"11 10 2000 0 0 1000","runs":"[[1,20],[1,20],[1,40],[0,60],[1,60]]"},{"action":{"resolve":["1:20",2020]},"dom":"21 10 2020 22 20 1020","runs":"[[1,40],[0,60],[1,60]]"},{"action":{"update":[[2,42],[0,40]]},"dom":"21 10 2020 22 20 1020","runs":"[[1,40],[0,60],[1,60],[0,80],[1,80]]"},{"action":{"resolve":["1:60",2060]},"dom":"21 10 2020 22 20 1020","runs":"[[1,40],[0,60],[0,80],[1,80]]"},{"action":{"update":[[1,31]]},"dom":"31 10 2020 22 20 1020","runs":"[[1,40],[0,60],[0,80],[1,80]]"},{"action":{"fork":[14,[[1,41]]]},"dom":"31 10 2020 22 20 1020","runs":"[[1,40],[0,60],[0,80],[1,80]]"},{"action":{"resolve":["1:40",2040]},"dom":"31 20 2040 32 40 1040","runs":"[[0,60],[0,80],[1,80]]"},{"action":{"resolve":["0:60",1060]},"dom":"31 30 2060 32 60 1060","runs":"[[0,80],[1,80]]"},{"action":{"resolve":["0:80",1080]},"dom":"31 30 2060 32 60 1060","runs":"[[1,80]]"},{"action":{"resolve":["1:80",2080]},"dom":"31 40 2080 42 80 1080","runs":"[]"},{"action":{"none":1},"dom":"31 40 2080 42 80 1080","runs":"[]"},{"action":{"none":1},"dom":"31 40 2080 42 80 1080","runs":"[]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_a; const obs = [];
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
