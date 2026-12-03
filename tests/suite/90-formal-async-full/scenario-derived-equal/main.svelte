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

	globalThis.__formal_async_full_scenario_derived_equal = {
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

	let a0 = $derived(await q(0, (s0 ? 0 : 0)));
</script>

<p><b>{s0}</b><b>{a0}</b><b>{await q(1, a0)}</b></p>
