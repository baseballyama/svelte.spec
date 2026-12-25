<script>
	let props = $props();
</script>

{#snippet s(a = props.$$x)}{a}{/snippet}
{@render s()}
