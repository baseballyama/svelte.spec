<script>
	import { settled } from 'svelte';

	let text = $state('hello');
	const resolvers = [];

	function push(value) {
		if (value === 'hello') return value;
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}

	async function update() {
		text = 'goodbye';
		await settled();
		console.log(document.querySelector('p').textContent);
	}
</script>

<button onclick={update}>update</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{await push(text)}</p>
