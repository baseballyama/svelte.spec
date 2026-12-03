<script>
	import { fork } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s2 + s1) + (s1 + s2)));
	let d1 = $derived(((s2 + s1) ? d0 : d0));

	const pending = [];
	const forks = new Map();

	function q(j, request) {
		return new Promise((resolve) => pending.push({ key: `${j}:${request}`, resolve }));
	}

	function set(writes) {
		for (const [i, v] of writes) {
			if (i === 0) s0 = v;
			else if (i === 1) s1 = v;
			else if (i === 2) s2 = v;
		}
	}

	globalThis.__formal_async_gen_02_034 = {
		update: set,
		fork: (t, writes) => forks.set(t, fork(() => set(writes))),
		commit: (t) => forks.get(t).commit(),
		discard: (t) => forks.get(t).discard(),
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};
</script>

<p>{s2} {await q(2, ((d0 ? d0 : s1) ? s1 : s0))} {await q(0, ((s1 + 5) + (d1 ? s2 : s1)))} {s1} {await q(1, ((d0 ? s0 : d1) + (s1 + s2)))} {s0} {d0} {d1}</p>
