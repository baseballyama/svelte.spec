<script>
	let hr = 'hr';
	let none = null;
	let show = true;
</script>

<svelte:element this={'br'}>x</svelte:element><svelte:element this={hr}><!-- comment --></svelte:element><svelte:element this={'input'}><b><svelte:element this={'img'}>y</svelte:element></b></svelte:element><svelte:element this={'br'}></svelte:element><svelte:element this={'div'}>z<svelte:element this={'wbr'}>y</svelte:element></svelte:element><svelte:element this={none}>n</svelte:element>{#if show}<svelte:element this={'embed'}>e</svelte:element>{/if}
