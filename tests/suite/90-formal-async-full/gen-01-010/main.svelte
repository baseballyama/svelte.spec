<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	const pending = [];
	const calls = [];
	const aborted = [];

	function q(j, request, signal) {
		const key = `${j}:${request}`;
		calls.push(key);
		if (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_full_gen_01_010 = {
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

	let a0 = $derived(await q(0, (s0 + s1)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(a0 + 1)}</b><b>{(s0 + s0)}</b></p><svelte:boundary><div><b>{s2}</b><b>{await q(1, ((s2 + a0) + 3))}</b><b>{await q(2, ((s1 + s2) + 2))}</b><b>{await q(3, ((s2 + s0) + (s2 + s0)))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div></svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary>
