<script>
	import { hydratable } from 'svelte';
	let { fail = false } = $props();
	const v = hydratable('k', () => 42);
	const name = await (fail ? Promise.reject(new Error('rejected')) : Promise.resolve('world'));
</script>

<p>{name} {v}</p>
