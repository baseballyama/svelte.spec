<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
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

	globalThis.__formal_async_ext_reject_01_007 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
			}
		},
		pending,
		all,
		resolve(key, value, poison) {
			const calls = pending.filter((p) => p.key === key);
			for (const p of calls) {
				pending.splice(pending.indexOf(p), 1);
				if (value < 0) p.reject(new Error(String(value)));
				else p.resolve(p.signal?.aborted && poison !== undefined ? poison : value);
			}
			return calls.length;
		}
	};
</script>

<p><b>{s0}</b><b>{s1}</b></p><svelte:boundary><div><b>{(s1 + 5)}</b><b>{d1}</b><svelte:boundary><div><b>{await q(0, s1)}</b></div>{#snippet failed()}<i>f3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}{#snippet failed()}<i>f1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p2</i>{/snippet}{#snippet failed()}<i>f2</i>{/snippet}</svelte:boundary>
