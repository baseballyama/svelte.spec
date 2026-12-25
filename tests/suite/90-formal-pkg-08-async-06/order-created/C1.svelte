<script>
	const { api } = $props();
	const { log } = api;

	$effect.pre(() => void log(2, api.s1));
	$effect(() => void log(4, api.s1));
</script>

{#key log(3, api.s1)}-{/key}
