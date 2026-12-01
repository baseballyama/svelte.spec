<script>
	import { hydratable } from 'svelte';
	const a = hydratable('k', () => ({ p: Promise.resolve(1) }));
	const b = hydratable('k', () => ({ p: new Promise((r) => setTimeout(() => r(1), 5)) }));
</script>

<p>{await a.p} {a === b}</p>
