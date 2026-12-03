<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + 4));
	let d1 = $derived(((s1 + s0) + d0));

	const pending = [];
	const calls = [];
	const aborted = [];

	function q(j, request, signal) {
		const key = `${j}:${request}`;
		calls.push(key);
		if (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_full_gen_01_020 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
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

	let a0 = $derived(await q(0, d0));
	let a1 = $derived(await q(1, ((s0 + s0) + (s0 + 3)), true));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{(s0 + d1)}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(2, (a1 + s1), true)}</b><b>{await q(3, a0, true)}</b><b>{await q(4, s1, true)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
