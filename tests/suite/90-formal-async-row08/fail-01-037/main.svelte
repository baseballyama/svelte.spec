<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s2 + s1) + s0));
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

	globalThis.__formal_async_row08_fail_01_037 = {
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

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><b>{await q(2, ((d0 + 3) + (d1 + d0)))}</b><svelte:boundary><div><b>{(d1 ? s0 : d1)}</b><b>{(d0 + s2)}</b><b>{await q(0, s0)}</b><b>{await q(1, (d0 + 3))}</b></div>{#snippet pending()}<i>p2</i>{/snippet}{#snippet failed()}<i>f2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}{#snippet failed()}<i>f1</i>{/snippet}</svelte:boundary>
