<script>
	import { hydratable } from 'svelte';
	hydratable('first', () => ({ p: Promise.reject(new Error('nope')) }));
	hydratable('k', () => 1);
	hydratable('k', () => 2);
</script>

<p>x</p>
