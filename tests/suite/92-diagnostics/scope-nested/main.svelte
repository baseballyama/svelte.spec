<script>
	import Widget from './Widget.svelte';
	let { x } = $props();
</script>

{#if x}<img src="a" />{/if}
{#snippet s()}<img src="b" />{/snippet}
<svelte:boundary><img src="c" /></svelte:boundary>
<svelte:head><meta aria-hidden="true" /></svelte:head>
<Widget><img src="d" /></Widget>
{@render s()}
