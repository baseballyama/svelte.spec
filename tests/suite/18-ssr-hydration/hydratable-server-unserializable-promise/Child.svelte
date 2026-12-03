<script>
	import { hydratable } from 'svelte';
	hydratable('q', () => Promise.resolve(Symbol('s')));
	console.log('child returned');
</script>

<p>child</p>
