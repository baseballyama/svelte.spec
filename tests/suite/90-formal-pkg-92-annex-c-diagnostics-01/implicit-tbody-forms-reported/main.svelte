<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<tbody aria-sort={x}></tbody>
<tbody aria-level="1"></tbody>
<tbody aria-sort {...rest}></tbody>
