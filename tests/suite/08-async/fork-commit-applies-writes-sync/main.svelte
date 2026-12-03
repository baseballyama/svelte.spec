<script>
	import { fork } from 'svelte';

	let n = $state(0);
	let f;
	const resolvers = [];

	function slow(value) {
		if (value === 0) return value;
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}
</script>

<button onclick={() => (f = fork(() => (n = 1)))}>fork</button>
<button onclick={() => {
	f.commit();
	console.log(`after commit ${n}`);
}}>commit</button>
<button onclick={() => resolvers.shift()?.()}>resolve</button>

<p>{await slow(n)}</p>
