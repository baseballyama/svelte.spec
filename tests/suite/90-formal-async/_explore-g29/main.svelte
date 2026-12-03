<script>
	import { fork } from 'svelte';
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(((s0 + s0) ? (s0 + s1) : s0));
	let d1 = $derived(((d0 + d0) + 5));
	const pending = []; const forks = new Map();
	function q(j, request) { console.log('call ' + j + ':' + request); return new Promise((resolve) => pending.push({ key: j + ':' + request, resolve })); }
	function set(ws) { for (const [i, v] of ws) { if (i === 0) s0 = v; else if (i === 1) s1 = v; } }
	globalThis.__x_g29 = { update: set, fork: (t, ws) => forks.set(t, fork(() => set(ws))), commit: (t) => forks.get(t).commit(), discard: (t) => forks.get(t).discard(),
		resolve(key, value) { for (const p of pending.filter((p) => p.key === key)) { pending.splice(pending.indexOf(p), 1); p.resolve(value); } } };
</script>
<p>{d1} {await q(2, (s1 + 1))} {await q(0, ((s1 + s1) + s1))} {await q(1, (d0 + s1))} {d0} {s1} {s0}</p>
