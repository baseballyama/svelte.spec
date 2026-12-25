<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<b is="x-b"></b>
<div className="a">{#if f}<i className={f}></i>{/if}</div>
<label htmlFor="c"><input id="c"></label>
