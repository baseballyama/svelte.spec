<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<thead aria-sort={x}></thead>
<thead aria-level="1"></thead>
<thead aria-sort {...rest}></thead>
