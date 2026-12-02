<script>
	import Child from './Child.svelte';
	let items = $state(['a', 'b']);
</script>

{#snippet list(prefix)}{#each items as item (item)}<i>{prefix}{item}</i>{/each}{/snippet}

<button onclick={() => items.unshift('z')}>add</button>
<p>{@render list('1')}{@render list('2')}</p>
<Child>{#each items as item}<i>{item}</i>{/each}</Child>
<svelte:element this="section">{#each items as item}<i>{item}</i>{/each}</svelte:element>
<svelte:boundary>{#each items as item}<u>{item}</u>{/each}</svelte:boundary>
{#key items.length}{#each items as item}<b>{item}</b>{/each}{/key}
