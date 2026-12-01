<script>
	import { getContext } from 'svelte';
</script>

<p>{getContext('k') ?? 'none'}</p>
