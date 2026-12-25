<script>
	import Child from './Child.svelte';
	let s = 'p';
</script>

<div><!-- svelte-ignore a11y_missing_attribute --><b></b><img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{s}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{@html s}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{#if s}x{/if}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{#each [1] as i}{i}{/each}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{#key s}x{/key}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{#await s}x{/await}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{@render g()}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{@debug s}<img></div>
<div><!-- svelte-ignore a11y_missing_attribute --><svelte:element this={s} /><img></div>
<div><!-- svelte-ignore a11y_missing_attribute --><Child /><img></div>
<div><!-- svelte-ignore a11y_missing_attribute -->{#snippet g()}x{/snippet}<img></div>
