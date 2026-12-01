<script>
	import { fork } from 'svelte';

	let n = $state(1);
	let a = $derived(await Promise.resolve(n * 2));
</script>

<button onclick={() => fork(() => { n = 5; })}>fork</button>
<p>{a}</p>
