<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<svelte:element this={tag} role="command" />
<svelte:element this={tag} role="composite" />
<svelte:element this={tag} role="input" />
<svelte:element this={tag} role="landmark" />
<svelte:element this={tag} role="range" />
<svelte:element this={tag} role="roletype" />
<svelte:element this={tag} role="section" />
<svelte:element this={tag} role="sectionhead" />
<svelte:element this={tag} role="select" />
<svelte:element this={tag} role="structure" />
<svelte:element this={tag} role="widget" />
<svelte:element this={tag} role="window" />
