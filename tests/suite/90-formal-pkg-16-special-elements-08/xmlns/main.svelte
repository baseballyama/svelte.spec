<script>
	import Child from './Child.svelte';
	let { t: t_, u: u_, c: c_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	let c = $state.raw(c_);
	export function set(s) {
		({ t, u, c } = s);
	}
</script>

<svelte:element this={t} xmlns="http://www.w3.org/2000/svg">
	<svelte:element this={u}></svelte:element>
	{#if c}
		<svelte:element this={u}></svelte:element>
	{/if}
</svelte:element>
<div>
	{#if c}
		<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
	{:else}
		<svelte:element this={u} xmlns="http://www.w3.org/2000/svg"></svelte:element>
	{/if}
</div>
<svg>
	<foreignObject>
		<svelte:element this={t} xmlns="http://www.w3.org/2000/svg">
			<svelte:element this={u}></svelte:element>
		</svelte:element>
	</foreignObject>
</svg>
<math>
	<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
</math>
<Child t={t}>
	<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
</Child>
