<script>
	import { hydratable } from 'svelte';
	let { value } = $props();
	await new Promise((r) => setTimeout(r, 5));
	const c =
		value ??
		hydratable('child', () => {
			console.log('fn child');
			return 'child ' + (globalThis.__ssr18_side ?? 'server');
		});
</script>

<span>{c}</span>
