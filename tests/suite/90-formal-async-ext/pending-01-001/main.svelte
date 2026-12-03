<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(s1);
	let d1 = $derived(s0);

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

	globalThis.__formal_async_ext_pending_01_001 = {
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

	let a0 = $derived(await q(0, (s1 + d0)));
</script>

<p><i class="c">{$effect.pending()}</i><b>{s0}</b><b>{s1}</b><b>{s1}</b><b>{a0}</b><b>{await q(1, (a0 ? (d0 + a0) : s1))}</b></p><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{(s1 ? s0 : d0)}</b><b>{await q(3, (a0 ? (s0 + 1) : d1))}</b><svelte:boundary><div><i class="c">{$effect.pending()}</i></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{await q(2, ((a0 + a0) + (s0 ? a0 : s0)))}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
