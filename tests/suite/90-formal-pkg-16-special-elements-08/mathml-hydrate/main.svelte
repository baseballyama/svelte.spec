<script>
	let { t: t_, u: u_, c: c_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	let c = $state.raw(c_);
	export function set(s) {
		({ t, u, c } = s);
	}
</script>

<math>
	<svelte:element this={t}></svelte:element>
	<mrow>
		<svelte:element this={u}>
			<svelte:element this={t}></svelte:element>
		</svelte:element>
		{#if c}
			<svelte:element this={t}></svelte:element>
		{/if}
	</mrow>
</math>
