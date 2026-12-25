<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<body ARIA-CHECKED="true">x</body>
<body aria-label="a" {...rest}>x</body>
<body role={x} aria-sort="none">x</body>
