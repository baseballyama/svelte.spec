<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<body aria-sort={x}>x</body>
<body aria-level="1">x</body>
<body aria-sort {...rest}>x</body>
