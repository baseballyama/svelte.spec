<script>
	import { getContext } from 'svelte';
	export let name = 'x';
	const greeting = getContext('greeting') ?? 'none';
</script>

<p>{greeting} {name}</p>
