<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-activedescendant="">x</svelte:element>
<svelte:element this={tag} aria-activedescendant>x</svelte:element>
<svelte:element this={tag} aria-activedescendant=''>x</svelte:element>
