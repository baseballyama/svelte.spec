<script>
	import { hydratable } from 'svelte';
	hydratable('k', () => ({ p: Promise.reject(new Error('nope')) }));
	hydratable('k', () => 2);
	const late = new Promise((_, reject) => setTimeout(() => reject(new Error('content failed')), 5));
</script>

<p>{await late}</p>
