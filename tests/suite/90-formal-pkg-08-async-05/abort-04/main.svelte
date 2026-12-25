<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	// the calls of `q`: `key` is the expression and its request, `signal` that of the evaluation
	const calls = [];

	function q(j, request) {
		const call = { key: `${j}:${request}`, signal: getAbortSignal(), settled: false };
		calls.push(call);
		return new Promise((resolve) => (call.resolve = resolve));
	}

	const values = () => [s0, s1, s2];

	function write([i, v]) {
		if (i === 0) s0 = v;
		else if (i === 1) s1 = v;
		else if (i === 2) s2 = v;
	}

	globalThis.__formal_pkg_08_async_05_abort_04 = {
		calls,
		values,
		update: (writes) => writes.forEach(write),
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

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(0, s0)}</b><b>{await q(1, s0 + s1)}</b></p>
