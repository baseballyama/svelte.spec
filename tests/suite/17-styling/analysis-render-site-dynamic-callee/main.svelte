<script>
	let c = $state(true);
</script>

{#snippet s()}<p class="s">x</p>{/snippet}
{#snippet t()}<p class="t">x</p>{/snippet}

<div class="dyn">{@render (c ? s : s)()}</div>

<style>
	.dyn .t { color: red; }
</style>
