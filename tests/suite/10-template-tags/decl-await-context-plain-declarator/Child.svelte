<script>
	import { getContext } from 'svelte';
</script>

{#if true}
	{const a = await Promise.resolve(1), b = getContext('greeting')}
	<p>{a} {b}</p>
{/if}
