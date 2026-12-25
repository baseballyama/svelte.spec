<script>
	import Child from './Child.svelte';
	export let v = '', node = undefined, o = {};
	$: w = v + 1;
	function f() {}
</script>
{#key v}<svelte:boundary onerror={f}>{#each [1, 2] as n3, i3}{n3 + i3}<textarea value={v}>x</textarea>{v}<!-- c -->{:else}t <box />{/each}{#snippet failed(e)}{e}{/snippet}</svelte:boundary>{/key}<svelte:component this={Child} onpick={f} {@attach f} /><slot name="n4">{#if v}<svelte:self><div><textarea value={v}>x</textarea>{v}</div></svelte:self>{/if}<svelte:component this={Child} bind:value={v} bind:this={node} /><slot name="n7">{#if v}t {:else if o}<textarea value={v}>x</textarea>{:else}<box />{/if}{#each [1, 2] as n9, i9 (n9)}{n9 + i9}{v}{v}{v}{:else}{v}{/each}<svelte:element this={v}><!-- c --></svelte:element></slot></slot>
