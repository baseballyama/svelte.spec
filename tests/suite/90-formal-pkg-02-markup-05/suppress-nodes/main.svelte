<script>
	import Child from './Child.svelte';
	let s = 1;
</script>

<!-- svelte-ignore a11y_missing_attribute -->
{#if s}
	<img>
	<!-- svelte-ignore attribute_quoted -->
	{#key s}<Child a="{s}"><img></Child>{/key}
	<Child b="{s}" />
{/if}
<!-- svelte-ignore block_empty -->{#each [1] as i} {/each}{#each [2] as j} {/each}
<!-- svelte-ignore attribute_quoted --><Child c="{s}" />
<!-- svelte-ignore slot_element_deprecated --><slot />
