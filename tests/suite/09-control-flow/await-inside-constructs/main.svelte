<script>
	import Child from './Child.svelte';
	let resolve;
	const promise = new Promise((r) => (resolve = r));
</script>

{#snippet s()}{#await promise}<i>…</i>{:then v}<i>{v}</i>{/await}{/snippet}

<button onclick={() => resolve('ok')}>resolve</button>
<p>{@render s()}{@render s()}</p>
<Child>{#await promise}<i>…</i>{:then v}<i>{v}</i>{/await}</Child>
<svelte:element this="section">{#await promise}<i>…</i>{:then v}<i>{v}</i>{/await}</svelte:element>
{#key 1}{#await promise}<u>…</u>{:then v}<u>{v}</u>{/await}{/key}
