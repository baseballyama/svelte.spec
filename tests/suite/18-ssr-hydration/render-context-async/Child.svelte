<script>
	import { getContext } from 'svelte';
	const before = getContext('given');
	const value = await Promise.resolve('later');
</script>

<span>{before} {value}</span>
