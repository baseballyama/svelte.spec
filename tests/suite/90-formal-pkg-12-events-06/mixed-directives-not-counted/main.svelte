<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<svelte:window on:click={f} />
<svelte:document on:click={f} />
<svelte:body on:click={f} />
<Child on:click={f} />
<svelte:component this={Child} on:click={f} />
<button onclick={f}>a</button>
