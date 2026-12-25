<svelte:options customElement="ce-f-p1902-static" />
<script>
	export let a;
</script>

{#if $$slots.b}c{/if}
{@render a?.()}
