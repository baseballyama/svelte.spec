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

<math>
	<svelte:element this={t}></svelte:element>
	{#if c}
		<mrow>
			<svelte:element this={u}></svelte:element>
		</mrow>
	{:else}
		<svelte:element this={u}>
			<svelte:element this={t}></svelte:element>
		</svelte:element>
	{/if}
	{#each xs as x (x)}
		<svelte:element this={x}></svelte:element>
	{/each}
</math>
<p>
	<svelte:element this={h}></svelte:element>
</p>
