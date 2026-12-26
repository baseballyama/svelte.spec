<script>
	let { xs: xs_ } = $props();
	let xs = $state.raw(xs_);
	export function set(s) {
		({ xs } = s);
	}
</script>

{#each xs as { k, t, n } (k)}
	<svelte:element this={t} xmlns={n}></svelte:element>
{/each}
