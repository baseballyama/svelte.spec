<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<svelte:element this={tag} aria-hidden="false">x</svelte:element>
<svelte:element this={tag} aria-hidden>x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" tabindex="-1">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a" {...x}>x</svelte:element>
<svelte:element this={tag} aria-labeledby="a">x</svelte:element>
