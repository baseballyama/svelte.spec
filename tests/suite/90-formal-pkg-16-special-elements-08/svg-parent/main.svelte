<script>
	let { t: t_, u: u_, c: c_, xs: xs_, h: h_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	let c = $state.raw(c_);
	let xs = $state.raw(xs_);
	let h = $state.raw(h_);
	export function set(s) {
		({ t, u, c, xs, h } = s);
	}
</script>

<p>
	<svelte:element this={h}></svelte:element>
</p>
<svg>
	<svelte:element this={t}></svelte:element>
	{#if c}
		<svelte:element this={t}></svelte:element>
	{:else}
		<svelte:element this={u}></svelte:element>
	{/if}
	{#each xs as x (x)}
		<svelte:element this={x}></svelte:element>
	{:else}
		<svelte:element this={t}></svelte:element>
	{/each}
	{#key u}
		<svelte:element this={t}></svelte:element>
	{/key}
	{#await t then w}
		<svelte:element this={w}></svelte:element>
	{/await}
	<g>
		{#if c}
			{#each xs as x}
				<svelte:element this={u}></svelte:element>
			{/each}
		{/if}
	</g>
	<a>
		<svelte:element this={t}></svelte:element>
	</a>
	<svelte:element this={u}>
		<svelte:element this={t}></svelte:element>
		{#if c}
			<svelte:element this={t}>
				<svelte:element this={u}></svelte:element>
			</svelte:element>
		{/if}
	</svelte:element>
	<svelte:boundary>
		<svelte:element this={t}></svelte:element>
	</svelte:boundary>
</svg>
