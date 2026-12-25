<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<details aria-sort={x}>x</details>
<details aria-level="1">x</details>
<details aria-sort {...rest}>x</details>
