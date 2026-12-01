<script>
	import Child from './Child.svelte';
	const a = () => {};
	let tag = $state('div');
</script>

<div {@attach a}></div>
<div { @attach a }></div>
<div {@attach
	a
}></div>
<div class="x" {@attach a} id="y" {@attach a}></div>
<div {@attach (a)}></div>
<svelte:element this={tag} {@attach a} />
<Child {@attach a} />
<svelte:component this={Child} {@attach a} />
<svelte:window {@attach a} />
<svelte:document {@attach a} />
<svelte:body {@attach a} />
