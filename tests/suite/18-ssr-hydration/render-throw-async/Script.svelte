<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('destroy'));
	const v = await Promise.resolve(1);
	throw globalThis.__ssr18_errors.late;
</script>

<p>{v}</p>
