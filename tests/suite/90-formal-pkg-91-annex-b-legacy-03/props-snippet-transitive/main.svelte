<script module>
	export { s };
</script>

{#snippet s()}{@render t()}{/snippet}
{#snippet t()}{#if true}<button on:click={() => $$props.a}>a</button>{/if}{/snippet}
