<script>
	let { a, children } = $props();
</script>

<!-- about a11y_no_redundant_roles, a11y_accesskey -->
<ul role="list" accesskey="k{a}"><li>{a}</li></ul>
{@render children?.()}
