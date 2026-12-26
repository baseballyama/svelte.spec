<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button onclick={f, f}>a</button>
<slot onclick="x" onfoo />
<svelte:component this={Child} onclick="x" onfoo />
{#if e}<svelte:self onclick="x" />{/if}
<Child onclick={f}{f} />
