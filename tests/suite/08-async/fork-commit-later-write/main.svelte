<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let other = $state(0);
	let f = null;
</script>

<button onclick={() => {
	f = fork(() => {
		count += 1;
		other += 1;
	});
}}>fork</button>
<button onclick={() => (count = 5)}>set</button>
<button onclick={() => f.commit().then(() => console.log(`committed ${count} ${other}`))}>commit</button>

<p>{count} {other}</p>
