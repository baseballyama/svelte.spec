<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let other = $state(0);
</script>

<button onclick={() => {
	count += 1;
	fork(() => {
		other += 1;
	});
}}>go</button>

<p>{count} {other}</p>
