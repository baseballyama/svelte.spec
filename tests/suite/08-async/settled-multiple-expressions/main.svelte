<script>
	import { settled } from 'svelte';

	let n = $state(0);
	const resolvers = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}

	async function update() {
		n = 1;
		await settled();
		console.log(document.querySelector('output').textContent);
	}
</script>

<button onclick={update}>update</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<output>{await push(n)} {await push(n * 10)}</output>
