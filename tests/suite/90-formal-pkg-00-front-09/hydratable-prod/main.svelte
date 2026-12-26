<script>
	import { hydratable } from 'svelte';

	const v = hydratable('k', () => 1);
</script>

<p>{v}</p>
