<script>
	import { fork } from 'svelte';
	let x = $state(0);
	const pending = [];
	function f(a) {
		if (a === 0) return 'v0';
		return new Promise((r) => pending.push({ key: `${a}`, go: () => r(`v${a}`) }));
	}
	globalThis.__pending = pending;
	let fk = null;
</script>

<button onclick={() => { fk = fork(() => { x = 5; }); }}>fork</button>
<button onclick={() => fk.discard()}>discard</button>
<button onclick={() => fk.commit()}>commit</button>
<button onclick={() => x++}>inc</button>
<p>{x} {await f(x)} {$effect.pending()}</p>
