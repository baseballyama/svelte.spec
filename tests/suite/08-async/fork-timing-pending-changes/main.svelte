<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let other = $state(0);
	let pending;
</script>

<button onclick={() => {
	count += 1;
	pending = fork(() => {
		other += 1;
	});
}}>go</button>
<button onclick={() => pending.discard()}>discard</button>

<p>{count} {other}</p>
