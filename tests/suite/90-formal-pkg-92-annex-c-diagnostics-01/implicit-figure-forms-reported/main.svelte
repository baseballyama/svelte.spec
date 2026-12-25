<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<figure aria-sort={x}>x</figure>
<figure aria-level="1">x</figure>
<figure aria-sort {...rest}>x</figure>
