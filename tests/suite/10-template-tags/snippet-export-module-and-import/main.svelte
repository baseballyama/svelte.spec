<script module>
	const prefix = '#';
	export { greet };
</script>

<script>
	import { tick } from 'svelte';
</script>

{#snippet greet(name)}
	{#snippet inner()}{name}{/snippet}
	{prefix}{Math.max(1, 2)}{typeof tick}{@render inner()}
{/snippet}
