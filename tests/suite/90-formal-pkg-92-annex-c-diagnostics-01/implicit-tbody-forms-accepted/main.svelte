<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<tbody ARIA-CHECKED="true"></tbody>
<tbody aria-label="a" {...rest}></tbody>
<tbody role={x} aria-sort="none"></tbody>
