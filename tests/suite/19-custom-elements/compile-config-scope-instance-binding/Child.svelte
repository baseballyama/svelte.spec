<svelte:options
	customElement={{
		tag: 'ce-t-config-scope-instance',
		extend: (C) => {
			globalThis.__ce_t_scope_seen = typeof local;
			return C;
		}
	}}
/>

<script>
	const local = 'instance';
</script>

<p>{local}</p>
