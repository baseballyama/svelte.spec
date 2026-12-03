<script>
	import { fork } from 'svelte';

	let n = $state(1);
	let a = $derived(await Promise.resolve(n * 2));
	let pending;
</script>

<button onclick={() => (pending = fork(() => { n = 5; }))}>fork</button>
<button onclick={() => pending.discard()}>discard</button>
<p>{a}</p>
