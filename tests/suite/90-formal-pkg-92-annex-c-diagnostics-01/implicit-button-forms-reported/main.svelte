<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button aria-sort={x}>x</button>
<button aria-level="1">x</button>
<button aria-sort {...rest}>x</button>
