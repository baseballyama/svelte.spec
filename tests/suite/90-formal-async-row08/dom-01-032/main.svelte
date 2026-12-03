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
		// signals that user code makes from the signal of the evaluation (Row08Dom.lean)
		const user = sig ? new AbortController() : null;
		const dep = sig ? AbortSignal.any([signal]) : null;
		const mix = sig ? AbortSignal.any([signal, user.signal]) : null;
		return new Promise((resolve, reject) => {
			const call = { key, resolve, reject, signal, user, dep, mix };
			pending.push(call);
			all.push(call);
		});
	}

	globalThis.__formal_async_row08_dom_01_032 = {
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

	let a0 = $derived(await q(0, (s2 + (s1 + s2)), true));
	let a1 = $derived(await q(1, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{s0}</b><b>{await q(2, (a1 + a0))}</b><b>{await q(3, ((d0 + a1) + (a0 + s0)))}</b></p><svelte:boundary><div><b>{a1}</b><b>{await q(4, (d0 + a1), true)}</b></div></svelte:boundary><svelte:boundary><div></div></svelte:boundary>
