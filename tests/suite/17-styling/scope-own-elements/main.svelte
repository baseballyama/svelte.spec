<script>
	let show = $state(true);
</script>

{#snippet s()}<p class="snippet">s</p>{/snippet}
<p class="top">a</p>
{#if show}<p class="if">b</p>{/if}
{@render s()}

<style>
p { color: red; }
</style>
