<script>
	import { fork } from 'svelte';

	let count = $state(0);
</script>

<button onclick={() => {
	fork(() => {
		count += 1;
		fork(() => {});
	});
}}>go</button>

<p>{count}</p>
