<script>
	import { hydratable } from 'svelte';
	const a = hydratable('k', () => ({ n: 1 }));
	const b = hydratable('k', () => ({ n: 2 }));
</script>

<p>{a.n} {b.n}</p>
