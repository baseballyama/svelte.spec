<script>
	import { hydratable } from 'svelte';
	const v = hydratable('p', () => ({ p: Promise.resolve(() => 1) }));
	console.log('returned');
</script>

<p>x</p>
