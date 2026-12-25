<script>
	import Child from './Child.svelte';
	export let v = '', node = undefined, o = {};
	$: w = v + 1;
	function f() {}
</script>
<Child><Child bind:open={() => v, (x) => (v = x)}>{#if v}{@const n3 = v}{n3}{@debug v}<!-- c --><!-- c -->{/if}</Child></Child><svelte:element this={v} title={v}><Child bind:value={v} bind:this={node}>{#each [1, 2] as n6, i6}{n6 + i6}<textarea value={v}>x</textarea>{v}{:else}<textarea value={v}>x</textarea>{/each}{#key v}{v}{/key}<box>t <!-- c --></box></Child></svelte:element><svelte:component this={Child} /><slot name="n9">{#each [1, 2] as n10, i10 (n10)}{n10 + i10}<box class:on={v}><textarea value={v}>x</textarea></box>{:else}{#key v}<textarea value={v}>x</textarea>t <box />{/key}{/each}<Child><Child><!-- c --><box /></Child><Child title={v} {@attach f}>t </Child><p>t <textarea value={v}>x</textarea></p></Child></slot>
