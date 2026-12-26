<script>
	let tag = $state.raw('div');
	let show = true;

	export function set(values) {
		if ('tag' in values) tag = values.tag;
	}
</script>

<p>{#if show}<svelte:element this={tag}>t</svelte:element>{/if}</p>
