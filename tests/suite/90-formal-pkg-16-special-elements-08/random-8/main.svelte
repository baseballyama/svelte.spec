<script>
	import Child from './Child.svelte';
	let { t0: t0_, t1: t1_, t2: t2_, n0: n0_, n1: n1_, c0: c0_, c1: c1_, xs: xs_ } = $props();
	let t0 = $state.raw(t0_);
	let t1 = $state.raw(t1_);
	let t2 = $state.raw(t2_);
	let n0 = $state.raw(n0_);
	let n1 = $state.raw(n1_);
	let c0 = $state.raw(c0_);
	let c1 = $state.raw(c1_);
	let xs = $state.raw(xs_);
	export function set(s) {
		({ t0, t1, t2, n0, n1, c0, c1, xs } = s);
	}
</script>

<svelte:element this={t2}>
	{#if c1}
		{#key t1}
			<svelte:element this={t1} xmlns={n0}>
				<svelte:element this={t2} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
			</svelte:element>
			{#key t1}
				<svelte:element this={t1}></svelte:element>
				<svelte:element this={t0} xmlns="other"></svelte:element>
			{/key}
		{/key}
		<svg>
			<svelte:element this={t1} xmlns="other">
				<svelte:element this={t0} xmlns="other"></svelte:element>
			</svelte:element>
		</svg>
	{:else}
		<svelte:element this={t1}>
			{#key t1}
				<svelte:element this={t2} xmlns="other"></svelte:element>
				<svelte:element this={t1} xmlns="other"></svelte:element>
			{/key}
			<svelte:element this={t0} xmlns={n1}>
				<svelte:element this={t2}></svelte:element>
			</svelte:element>
		</svelte:element>
		<svelte:element this={t0}>
			<Child t={t1} n={n0}>
				<svelte:element this={t2}></svelte:element>
			</Child>
		</svelte:element>
	{/if}
	<svg>
		<svelte:element this={t2}></svelte:element>
		<svelte:element this={t2}>
			{#key t1}
				<svelte:element this={t2}></svelte:element>
			{/key}
			<Child t={t0} n={n0}>
				<svelte:element this={t0} xmlns="other"></svelte:element>
				<svelte:element this={t1}></svelte:element>
			</Child>
		</svelte:element>
	</svg>
</svelte:element>
