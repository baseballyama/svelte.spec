<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<details ARIA-CHECKED="true">x</details>
<details aria-label="a" {...rest}>x</details>
<details role={x} aria-sort="none">x</details>
