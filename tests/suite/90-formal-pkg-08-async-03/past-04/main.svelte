<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2 + s0);

	// the calls of `q`: `key` is the expression and its request
	const calls = [];
	// the runs of the effects: the effect and the value that it read
	const effects = [];

	function q(j, request) {
		const call = { key: `${j}:${request}`, settled: false };
		calls.push(call);
		return new Promise((resolve) => (call.resolve = resolve));
	}

	// a call of `q` whose evaluation requests its abort signal
	function withSignal(j, request) {
		getAbortSignal();
		return q(j, request);
	}

	$effect(() => void effects.push([0, s0]));
	$effect(() => void effects.push([1, s1]));
	$effect(() => void effects.push([2, s2]));

	function update(writes) {
		for (const [i, v] of writes) {
			if (i === 0) s0 = v;
			else if (i === 1) s1 = v;
			else if (i === 2) s2 = v;
		}
	}

	globalThis.__formal_pkg_08_async_03_past_04 = {
		calls,
		effects,
		update,
		resolve(key, value) {
			const found = calls.filter((c) => c.key === key && !c.settled);
			for (const c of found) {
				c.settled = true;
				c.resolve(value);
			}
			return found.length;
		}
	};
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{d0}</b><b>{await withSignal(0, s0)}</b><b>{await q(1, s1 + s2)}</b></p>
