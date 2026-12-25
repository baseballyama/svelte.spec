<script>
	import { fork } from 'svelte';

	let a = $state(false);
	let b = $state(false);
	let n = $state(0);
	let f;
	let queued = [];

	function load(v) {
		return new Promise((resolve) => queued.push(() => resolve(v)));
	}
</script>

<button onclick={() => queued.splice(0).forEach((r) => r())}>resolve</button>
<button onclick={() => (b = true)}>show</button>
<button onclick={() => (f = fork(() => (a = true)))}>fork</button>
<button onclick={() => (b = false)}>hide</button>
<button onclick={() => n++}>update</button>
<button onclick={() => f.commit()}>commit</button>
<output>
	{#if a || b}
		<p>{n} {await load(n)}</p>
	{/if}
</output>
