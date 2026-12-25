<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<table ARIA-CHECKED="true"></table>
<table aria-label="a" {...rest}></table>
<table role={x} aria-sort="none"></table>
