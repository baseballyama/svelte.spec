<script>
	import { hydratable } from 'svelte';
	hydratable('k', () => ({ p: Promise.resolve(1) }));
	hydratable('k', () => ({ p: Promise.reject(new Error('nope')) }));
	hydratable('j', () => 1);
	hydratable('j', () => 2);
</script>

<p>x</p>
