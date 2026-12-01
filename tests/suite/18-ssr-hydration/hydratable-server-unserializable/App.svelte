<script>
	import { hydratable } from 'svelte';
	let { value } = $props();
	hydratable('data', () => ({ f: value }));
</script>

<p>x</p>
