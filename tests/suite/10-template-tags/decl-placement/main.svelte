<script>
	import Child from './Child.svelte';
</script>

{const hello = 'hello'}
<p>{hello}</p>
<div>
	{const hello = 'hi'}
	<span>{hello}</span>
</div>
<p>{hello}</p>
{#if true}{const v = 'if'}<i>{v}</i>{/if}
{#each [1] as x}{const v = 'each' + x}<i>{v}</i>{/each}
{#key 1}{const v = 'key'}<i>{v}</i>{/key}
{#snippet s()}{const v = 'snippet'}<i>{v}</i>{/snippet}
{@render s()}
<Child>{const v = 'component'}<i>{v}</i></Child>
