<script>
	import { fork } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s1 + 5) + (s0 + 4)));
	let d1 = $derived(((s2 + s1) + (s0 + d0)));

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

	globalThis.__formal_async_gen_04_040 = {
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

<p>{d1} {s1} {s2} {await q(0, ((s2 + s1) ? (s0 + s0) : d0))} {d0} {await q(1, (s0 ? (s1 ? s0 : s2) : (s0 + s2)))} {s0}</p>
