<script>
	import { getAbortSignal, settled } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s0 + s1) + (s2 + s1)));

	const pending = [];
	const all = [];

	function q(j, request, sig) {
		const key = `${j}:${request}`;
		const call = { key, signal: null, events: 0 };
		if (sig) {
			call.signal = getAbortSignal();
			call.signal.addEventListener('abort', () => call.events++);
		}
		all.push(call);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_int_signal_01_015 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
				else if (i === 2) s2 = v;
			}
		},
		pending,
		all,
		proms: [],
		settled(writes) {
			this.update(writes);
			const k = this.proms.length;
			this.proms.push(false);
			settled().then(() => (this.proms[k] = true));
		},
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};

	let a0 = $derived(await q(0, s1, true));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a0}</b><b>{s2}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(1, (d0 + s0), true)}</b><b>{await q(2, ((s2 + 3) + (d0 + s2)))}</b></div></svelte:boundary></div></svelte:boundary>
