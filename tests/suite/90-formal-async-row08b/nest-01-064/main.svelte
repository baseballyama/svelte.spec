<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s1);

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

	globalThis.__formal_async_row08b_nest_01_064 = {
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
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary onerror={() => {}}><div><b>{s2}</b><svelte:boundary onerror={() => {}}><div></div></svelte:boundary><svelte:boundary><div><span><b>{await q(0, ((s0 + d0) + s0))}</b></span><svelte:boundary><div><b>{await q(1, ((d0 + d0) + (s1 + d0)))}</b><span><b>{await q(2, ((d0 + d0) + (s1 + d0)))}</b></span></div>{#snippet pending()}<i>p4</i>{/snippet}{#snippet failed()}<i>f4</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p3</i>{/snippet}{#snippet failed()}<i>f3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
