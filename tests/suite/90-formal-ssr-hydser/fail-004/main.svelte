<script>
	import { hydratable } from 'svelte';
	const value = hydratable('v', () => (Promise.resolve([Promise.resolve([Promise.resolve(new Map([[[], new (class K {})()], [0, Infinity]]))])])));
</script>

<p>x</p>
