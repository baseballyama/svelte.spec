<script>
	import { getContext } from 'svelte';
	const value = getContext('k') ?? 'none';
</script>

<p>{value}</p>
