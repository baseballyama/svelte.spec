<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);

	const pending = [];
	const calls = [];
	const aborted = [];

	function q(j, request, signal) {
		const key = `${j}:${request}`;
		calls.push(key);
		if (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_full_scenario_nested = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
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
</script>

<p><b>{s0}</b><b>{await q(0, s0)}</b></p><svelte:boundary><div><b>{await q(1, s0)}</b><svelte:boundary><div><b>{await q(2, s0)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
