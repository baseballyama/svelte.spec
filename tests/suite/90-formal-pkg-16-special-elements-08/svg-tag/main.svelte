<script>
	import Child from './Child.svelte';
	let { t: t_, c: c_, xs: xs_ } = $props();
	let t = $state.raw(t_);
	let c = $state.raw(c_);
	let xs = $state.raw(xs_);
	export function set(s) {
		({ t, c, xs } = s);
	}
</script>

<svelte:element this={t}></svelte:element>
<div>
	{#if c}
		<svelte:element this={t}></svelte:element>
	{/if}
	{#each xs as x (x)}
		<svelte:element this={x}></svelte:element>
	{/each}
</div>
<svg>
	<g>
		<svelte:element this={t}></svelte:element>
	</g>
</svg>
<Child t={t}></Child>
