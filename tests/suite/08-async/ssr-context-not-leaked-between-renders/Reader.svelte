<script>
	import { getContext } from 'svelte';

	let { gate } = $props();

	async function read() {
		await gate;
		return getContext('secret');
	}
</script>

<p>{await read()}</p>
