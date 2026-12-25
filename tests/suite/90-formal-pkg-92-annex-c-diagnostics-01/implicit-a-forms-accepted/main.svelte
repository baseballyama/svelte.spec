<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<a ARIA-CHECKED="true">x</a>
<a aria-label="a" {...rest}>x</a>
<a role={x} aria-sort="none">x</a>
