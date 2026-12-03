<svelte:options runes />
<script>
	let { foo, depth = 0 } = $props();
	import Main from './main.svelte';
</script>

{#if depth < 1}
	<!-- svelte-ignore svelte_self_deprecated -->
	<svelte:self depth={depth + 1} class="{foo}" />
	<!-- svelte-ignore svelte_component_deprecated -->
	<svelte:component this={Main} depth={depth + 1} class="{foo}" />
{/if}
