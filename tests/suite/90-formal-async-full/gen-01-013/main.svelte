<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived((d0 + s2));

	const pending = [];
	const calls = [];
	const aborted = [];

	function q(j, request, signal) {
		const key = `${j}:${request}`;
		calls.push(key);
		if (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_full_gen_01_013 = {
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

	let a0 = $derived(await q(0, (d0 + s0)));
	let a1 = $derived(await q(1, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{s2}</b></p><svelte:boundary><div><b>{await q(3, d1)}</b></div></svelte:boundary><svelte:boundary><div><b>{(s1 + d1)}</b><b>{await q(4, (s1 + s1))}</b><svelte:boundary><div><b>{(s2 + s0)}</b><b>{await q(2, s2)}</b></div></svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
