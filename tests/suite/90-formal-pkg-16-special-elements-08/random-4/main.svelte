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

<Child t={t1} n={n0}>
	{#each xs as x (x.k)}
		<svelte:element this={x.t} xmlns={x.n}></svelte:element>
		<svelte:element this={t1}>
			<svelte:element this={t2} xmlns="http://www.w3.org/2000/svg">
				<svelte:element this={t0} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
			</svelte:element>
			{#if c0}
				<svelte:element this={t2} xmlns={n0}></svelte:element>
				<svelte:element this={t2}></svelte:element>
			{:else}
				<svelte:element this={t1}></svelte:element>
			{/if}
		</svelte:element>
	{/each}
	{#if c1}
		<svelte:boundary>
			<svelte:element this={t0}>
				<svelte:element this={t0} xmlns="other"></svelte:element>
				<svelte:element this={t1}></svelte:element>
			</svelte:element>
			<Child t={t0} n={n0}>
				<svelte:element this={t0} xmlns={n0}></svelte:element>
				<svelte:element this={t2} xmlns="other"></svelte:element>
			</Child>
		</svelte:boundary>
	{/if}
</Child>
{#if c1}
	{#if c0}
		<svelte:element this={t0} xmlns={n0}>
			<svelte:boundary>
				<svelte:element this={t2} xmlns="http://www.w3.org/2000/svg"></svelte:element>
			</svelte:boundary>
			<Child t={t2} n={n0}>
				<svelte:element this={t1}></svelte:element>
				<svelte:element this={t1}></svelte:element>
			</Child>
		</svelte:element>
	{/if}
{/if}
