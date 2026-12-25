<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button ARIA-CHECKED="true">x</button>
<button aria-label="a" {...rest}>x</button>
<button role={x} aria-sort="none">x</button>
