<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<svelte:window onclick={f} />
<svelte:document onclick={f} />
<svelte:body onclick={f} />
<Child onclick={f} />
<svelte:component this={Child} onclick={f} />
<slot onclick={f} />
<button OnClick={f} ONCLICK="x">a</button>
<button on:click={f}>a</button>
