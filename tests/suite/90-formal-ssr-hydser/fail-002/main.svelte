<script>
	import { hydratable } from 'svelte';
	const value = hydratable('v', () => (Promise.resolve(new Map([[[], Promise.resolve([Promise.reject(new Error("r"))])], [[], -12n]]))));
</script>

<p>x</p>
