<script>
	import { hydratable } from 'svelte';
	const data = hydratable('data', () => ({ p: Promise.reject(new Error('nope')) }));
</script>

<p>x</p>
