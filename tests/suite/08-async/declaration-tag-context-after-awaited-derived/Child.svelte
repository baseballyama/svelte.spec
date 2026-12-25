<script>
	import { getContext } from 'svelte';
</script>

{#if true}
	{const a = $derived(await 1), b = getContext('greeting')}
	<p>{a} {b}</p>
{/if}
