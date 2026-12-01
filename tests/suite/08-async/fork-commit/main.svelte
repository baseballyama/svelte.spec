<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let f = null;
	const resolvers = [];

	function load(value) {
		console.log(`load ${value}`);
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => {
	f = fork(() => {
		count += 1;
	});
	console.log(`after fork ${count}`);
}}>fork</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>
<button onclick={() => f.commit().then(() => console.log('committed'))}>commit</button>

<p>{count} {await load(count)}</p>
