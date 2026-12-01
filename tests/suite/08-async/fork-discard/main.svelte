<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let f = null;

	function load(value) {
		console.log(`load ${value}`);
		return Promise.resolve(value);
	}
</script>

<button onclick={() => {
	f = fork(() => {
		count += 1;
	});
}}>fork</button>
<button onclick={() => f.discard()}>discard</button>
<button onclick={() => f.commit().then(
	() => console.log('committed'),
	(e) => console.log(`rejected ${e instanceof Error}`)
)}>commit</button>
<button onclick={() => count += 10}>add</button>

<p>{count} {await load(count)}</p>
