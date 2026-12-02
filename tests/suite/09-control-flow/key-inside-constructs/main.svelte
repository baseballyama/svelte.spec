<script>
	import Child from './Child.svelte';
	let k = $state(1);
</script>

{#snippet s()}{#key k}<i>{k}</i>{/key}{/snippet}

<button onclick={() => k++}>next</button>
<p>{@render s()}{@render s()}</p>
<Child>{#key k}<i>{k}</i>{/key}</Child>
<svelte:element this="section">{#key k}<i>{k}</i>{/key}</svelte:element>
<svelte:boundary>{#key k}<u>{k}</u>{/key}</svelte:boundary>
{#if true}{#key k}<b>{k}</b>{/key}{/if}
