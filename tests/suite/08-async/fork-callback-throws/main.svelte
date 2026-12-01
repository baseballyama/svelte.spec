<script>
	import { fork } from 'svelte';

	let count = $state(0);
</script>

<button onclick={() => {
	try {
		fork(() => {
			count += 1;
			throw new Error('oops');
		});
	} catch (e) {
		console.log(e.message);
	}
}}>go</button>
<button onclick={() => count += 10}>add</button>

<p>{count}</p>
