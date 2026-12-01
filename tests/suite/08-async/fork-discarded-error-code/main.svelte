<script>
	import { fork } from 'svelte';

	let count = $state(0);
</script>

<button onclick={() => {
	const f = fork(() => {
		count += 1;
	});
	f.discard();
	f.commit();
}}>go</button>

<p>{count}</p>
