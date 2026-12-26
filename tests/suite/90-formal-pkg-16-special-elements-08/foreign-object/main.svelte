<script>
	let { t: t_, u: u_, c: c_, xs: xs_, g: g_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	let c = $state.raw(c_);
	let xs = $state.raw(xs_);
	let g = $state.raw(g_);
	export function set(s) {
		({ t, u, c, xs, g } = s);
	}
</script>

<svg>
	<svelte:element this={g}></svelte:element>
	<foreignObject>
		<svelte:element this={t}></svelte:element>
		{#if c}
			<svelte:element this={t}></svelte:element>
		{:else}
			<svelte:element this={u}>
				<svelte:element this={t}></svelte:element>
			</svelte:element>
		{/if}
		{#each xs as x (x)}
			<svelte:element this={x}></svelte:element>
		{/each}
		<div>
			<svelte:element this={t}></svelte:element>
		</div>
	</foreignObject>
	<svelte:element this={g}></svelte:element>
</svg>
