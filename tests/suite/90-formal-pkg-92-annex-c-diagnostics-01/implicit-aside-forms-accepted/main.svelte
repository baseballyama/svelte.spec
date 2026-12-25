<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<aside ARIA-CHECKED="true">x</aside>
<aside aria-label="a" {...rest}>x</aside>
<aside role={x} aria-sort="none">x</aside>
