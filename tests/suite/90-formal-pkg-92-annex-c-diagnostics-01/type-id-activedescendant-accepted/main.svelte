<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} aria-activedescendant=" ">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="	">x</svelte:element>
<svelte:element this={tag} aria-activedescendant=" ">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="true">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="false">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="mixed">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="True">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="FALSE">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="Mixed">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="true ">x</svelte:element>
<svelte:element this={tag} aria-activedescendant=" true">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="&#116;rue">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="0">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="1">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="undefined">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="null">x</svelte:element>
<svelte:element this={tag} aria-activedescendant="a b">x</svelte:element>
<svelte:element this={tag} aria-activedescendant=true>x</svelte:element>
<svelte:element this={tag} ARIA-ACTIVEDESCENDANT="nope">x</svelte:element>
<svelte:element this={tag} aria-activedescendant={''}>x</svelte:element>
<svelte:element this={tag} aria-activedescendant="{x}">x</svelte:element>
