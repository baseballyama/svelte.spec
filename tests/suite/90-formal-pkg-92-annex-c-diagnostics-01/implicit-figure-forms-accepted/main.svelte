<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<figure ARIA-CHECKED="true">x</figure>
<figure aria-label="a" {...rest}>x</figure>
<figure role={x} aria-sort="none">x</figure>
