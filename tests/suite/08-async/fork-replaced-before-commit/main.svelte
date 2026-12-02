<script>
	import { fork } from 'svelte';

	let value = $state(0);
	let count = $derived(value);
	let forked;

	$effect.pre(() => {
		console.log(count);
	});
</script>

<button onclick={() => {
	forked?.discard();
	forked = fork(() => {
		value++;
	});
}}>fork</button>
<button onclick={() => forked?.commit()}>commit</button>

<p>{count}</p>
