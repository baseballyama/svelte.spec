<script>
	import { getAbortSignal } from 'svelte';

	let { a, b, seen } = $props();
	seen(getAbortSignal());
</script>

{(await a) + (await b)}
