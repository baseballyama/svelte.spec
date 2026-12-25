<script>
	const { api } = $props();
	const { log } = api;

	$effect.pre(() => void log(2, api.s0));
	$effect.pre(() => void log(3, api.s1));
	$effect(() => void log(7, api.s0));
</script>

{#if log(4, api.s0) % 2}<i>{log(5, api.s1)}</i>{:else}<i>{log(6, api.s0)}</i>{/if}
