<script>
	import { hydratable } from 'svelte';
	const v = hydratable('k', () => 42);
</script>

<p>{v}</p>
