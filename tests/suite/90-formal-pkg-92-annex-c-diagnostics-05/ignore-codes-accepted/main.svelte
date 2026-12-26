<script>
	let { x, tag, C, f } = $props();
</script>

<!-- svelte-ignore a11y_hidden, a11y_missing_attribute --><img src="a">
<!-- svelte-ignore a11y_hidden -->
<!-- svelte-ignore a11y_missing_attribute -->
<img src="a">
<!-- svelte-ignore a11y_accesskey, a11y_positive_tabindex, a11y_no_noninteractive_tabindex -->
<p accesskey="a" tabindex="5"></p>
<!-- svelte-ignore a11y_accesskey -->
<svelte:element this={tag} accesskey="a"></svelte:element>
