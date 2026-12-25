<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-nope="a">x</svelte:element>
<my-element aria-nope="a" aria-nah>x</my-element>
