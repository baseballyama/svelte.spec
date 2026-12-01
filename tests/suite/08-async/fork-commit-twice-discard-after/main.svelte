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
<button onclick={() => f.commit().then(() => console.log(`committed ${count}`))}>commit</button>
<button onclick={() => f.discard()}>discard</button>

<p>{count}</p>
