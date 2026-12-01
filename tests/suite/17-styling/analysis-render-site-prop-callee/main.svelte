<script>
	let { children } = $props();
</script>

{#snippet s()}<p class="s">x</p>{/snippet}

<div class="prop">{@render children()}</div>
<span>{@render s()}</span>

<style>
	.prop .s { color: red; }
	span .s { color: red; }
</style>
