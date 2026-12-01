<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	await new Promise((r) => setTimeout(r, 5));
	const after = hydratable('after', () => {
		console.log('fn after');
		return 'after ' + (globalThis.__ssr18_side ?? 'server');
	});
</script>

<p>{after}</p>
<Child />
