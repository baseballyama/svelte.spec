<script>
	let tag = $state('custom-el');
	let attrs = { title: 'a"b' };
</script>

<svelte:element this={tag} {...attrs}><span>{1 + 1}</span></svelte:element>
<svelte:element this={'img'} alt="x">dropped</svelte:element>
<svelte:element this={null}>nothing</svelte:element>
