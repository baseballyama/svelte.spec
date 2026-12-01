<script>
	import { getContext } from 'svelte';
	let { name } = $props();
	const greeting = getContext('greeting');
</script>

<p>{greeting} {name}</p>
