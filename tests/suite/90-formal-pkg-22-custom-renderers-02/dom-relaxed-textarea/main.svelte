<svelte:options customRenderer={null} />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<textarea value="a">b</textarea>
<div>{#if f}<textarea value={f}>c {f}</textarea>{/if}</div>
