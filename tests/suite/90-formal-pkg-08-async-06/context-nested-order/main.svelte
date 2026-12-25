<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	let show = $state([true, true]);
	// `made`: the declarations, with the component whose context they see; `gone`: the teardowns
	const api = (globalThis.__formal_pkg_08_async_06_context_nested_order = { made: [], gone: [], calls: [], hide: (c) => (show[c] = false) });
</script>

{#if show[0]}<svelte:boundary><C0 {api} />{#snippet pending()}{/snippet}</svelte:boundary>{/if}
{#if show[1]}<svelte:boundary><C1 {api} />{#snippet pending()}{/snippet}</svelte:boundary>{/if}
