import { defineTest } from '#harness';
const steps = [{"action":{"resolve":["0:0",1000]},"dom":"0 0 1000","runs":"[]"},{"action":{"update":[[1,1]]},"dom":"0 0 1000","runs":"[[0,1]]"},{"action":{"update":[[0,10]]},"dom":"0 0 1000","runs":"[[0,1],[0,10]]"},{"action":{"update":[[0,20]]},"dom":"0 0 1000","runs":"[[0,1],[0,10],[0,20]]"},{"action":{"resolve":["0:20",1020]},"dom":"20 0 1020","runs":"[[0,21]]"},{"action":{"resolve":["0:10",1010]},"dom":"20 0 1020","runs":"[[0,21]]"},{"action":{"resolve":["0:21",1021]},"dom":"20 1 1021","runs":"[]"},{"action":{"none":1},"dom":"20 1 1021","runs":"[]"},{"action":{"none":1},"dom":"20 1 1021","runs":"[]"}];
export default defineTest({ spec: ['async.batch.atomic'], description: 'explore', kind: 'runtime', modes: ['client'], compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		const api = globalThis.__x_m1; const obs = [];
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
