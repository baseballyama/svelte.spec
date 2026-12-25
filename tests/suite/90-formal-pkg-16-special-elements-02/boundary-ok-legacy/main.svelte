<script>
	import Child from './Child.svelte';
	let h = () => {};
	let onkeydown = h, onerror = h, failed = null, pending = null, title = 'a';
	let tag = 'div', c = true, list = [1], promise = null, o = {};
</script>

<svelte:boundary {onerror} {failed} {pending}>a</svelte:boundary>
<svelte:boundary pending="{h}" onerror="{h}" failed={h}>a</svelte:boundary>
{#if c}<div><svelte:boundary failed='{failed}'>a</svelte:boundary></div>{/if}
<svelte:boundary>a</svelte:boundary>
<svelte:boundary />
