<script>
	import { hydratable } from 'svelte';
	const a = hydratable('k', () => ({ p: Promise.resolve(1) }));
	const b = hydratable('k', () => ({ p: Promise.resolve(2) }));
</script>

<p>{await a.p}</p>
