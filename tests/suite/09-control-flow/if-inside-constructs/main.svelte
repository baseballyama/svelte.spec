<script>
	import Child from './Child.svelte';
	let on = $state(false);
	let tag = $state('div');
</script>

{#snippet row(label)}{#if on}<b>{label}</b>{:else}<i>{label}</i>{/if}{/snippet}

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (tag = 'section')}>tag</button>
<p>{@render row('s1')}{@render row('s2')}</p>
<Child>{#if on}<b>child</b>{:else}<i>child</i>{/if}</Child>
<svelte:element this={tag}>{#if on}<b>el</b>{:else}<i>el</i>{/if}</svelte:element>
<svelte:boundary>{#if on}<b>boundary</b>{:else}<i>boundary</i>{/if}</svelte:boundary>
{#key tag}{#if on}<b>key</b>{:else}<i>key</i>{/if}{/key}
