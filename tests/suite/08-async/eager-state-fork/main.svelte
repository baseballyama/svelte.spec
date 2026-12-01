<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let f = null;
</script>

<button onclick={() => {
	f = fork(() => {
		count += 1;
	});
}}>fork</button>
<button onclick={() => f.commit()}>commit</button>

<p>{$state.eager(count)}</p>
