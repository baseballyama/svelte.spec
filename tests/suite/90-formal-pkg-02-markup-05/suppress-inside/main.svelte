<script>
	import Child from './Child.svelte';
	let s = $state(0);
	const f = (x) => x;
</script>

<!-- svelte-ignore a11y_missing_attribute, attribute_quoted, perf_avoid_nested_class -->
<section is="a-b"><Child a="{s}"><img></Child>{#if s}<img>{:else}{#each [1] as i}{i}<img>{:else}<b><img></b>{/each}{/if}
{#await s}<img>{:then}<img>{:catch}<img>{/await}{#key s}<img>{/key}{#snippet g()}<img>{/snippet}{@render g()}
<svelte:boundary><img>{#snippet failed()}<img>{/snippet}</svelte:boundary><button hidden="a" onclick={() => { class A {} return f(A); }}>x</button></section>
