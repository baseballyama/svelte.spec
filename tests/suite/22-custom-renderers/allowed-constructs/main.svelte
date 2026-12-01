<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	let v = $state(1);
	let c = $state();
	let tag = $state('a');
	function action(node) {}
	function attachment(node) {}
</script>
<Child bind:value={v} bind:this={c} />
<box use:action {@attach attachment} class:on={v} style:width="1px"></box>
<svelte:element this={tag} />
<svelte:boundary>{#if v}{#each [1] as i (i)}{#key v}{#await Promise.resolve(1) then x}{x}{/await}{/key}{/each}{/if}</svelte:boundary>
