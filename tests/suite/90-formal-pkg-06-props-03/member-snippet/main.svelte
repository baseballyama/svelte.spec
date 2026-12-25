<script>
	let props = $props();
</script>

{#snippet s(a)}{@const b = [a, props.$$slots]}{b}{/snippet}
{@render s(1)}
