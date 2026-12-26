<script>
	let { t: t_, u: u_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	export function set(s) {
		({ t, u } = s);
	}
</script>

<svelte:element this={t}>
	<svelte:element this={u}></svelte:element>
	{#if true}
		<svelte:element this={u}></svelte:element>
	{/if}
</svelte:element>
<svg>
	<svelte:element this={t}>
		<svelte:element this={u}></svelte:element>
	</svelte:element>
</svg>
<div>
	<svg>
		<svelte:element this={u}></svelte:element>
	</svg>
	<svelte:element this={u}></svelte:element>
</div>
