<script>
	import { hydratable } from 'svelte';
	const k = hydratable('k', () => new Promise((r) => setTimeout(() => r('other'), 5)));
	hydratable('other_only', () => 'other value');
</script>

<p>{await k}</p>
