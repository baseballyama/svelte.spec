<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s1);
	let d1 = $derived(d0);

	const pending = [];
	const all = [];

	function q(j, request, sig) {
		const key = `${j}:${request}`;
		const signal = sig ? getAbortSignal() : null;
		return new Promise((resolve, reject) => {
			const call = { key, resolve, reject, signal };
			pending.push(call);
			all.push(call);
		});
	}

	globalThis.__formal_async_row08_merge_01_050 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
				else if (i === 2) s2 = v;
			}
		},
		pending,
		all,
		resolve(key, value) {
			const calls = pending.filter((p) => p.key === key);
			for (const p of calls) {
				pending.splice(pending.indexOf(p), 1);
				if (value < 0) p.reject(new Error(String(value)));
				else p.resolve(value);
			}
			return calls.length;
		}
	};

	let a0 = $derived(await q(0, d0));
	let a1 = $derived(await q(1, ((s1 + a0) + s2)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(s1 + 4)}</b><b>{await q(3, (s0 + a1), true)}</b></p><svelte:boundary><div><b>{(s1 + s2)}</b><b>{await q(2, (s1 + a1), true)}</b><b>{await q(4, a1, true)}</b></div></svelte:boundary>
