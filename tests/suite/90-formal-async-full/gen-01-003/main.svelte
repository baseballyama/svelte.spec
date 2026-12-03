<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived(s2);

	const pending = [];
	const calls = [];
	const aborted = [];

	function q(j, request, signal) {
		const key = `${j}:${request}`;
		calls.push(key);
		if (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_full_gen_01_003 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
				else if (i === 2) s2 = v;
			}
		},
		pending,
		calls,
		aborted,
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};

	let a0 = $derived(await q(0, ((d1 ? s1 : d1) + 3), true));
	let a1 = $derived(await q(1, s1, true));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(4, ((s1 + s2) + s2), true)}</b></p><svelte:boundary><div><b>{(d1 ? d0 : s1)}</b><b>{await q(2, ((a0 + s0) + d0))}</b><b>{await q(3, (s0 + (s0 + 4)))}</b><svelte:boundary><div><b>{a1}</b><b>{d1}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
