<script>
	import Child from './Child.svelte';
	let { t: t_ } = $props();
	let t = $state.raw(t_);
	export function set(s) {
		({ t } = s);
	}
</script>

<svg>
	{#snippet s(y)}
		<svelte:element this={y}></svelte:element>
		<svg>
			<svelte:element this={y}></svelte:element>
		</svg>
	{/snippet}
	<Child t={t}>
		<svelte:element this={t}></svelte:element>
		<svg>
			<svelte:element this={t}></svelte:element>
		</svg>
	</Child>
	{@render s(t)}
	<svelte:element this={t}></svelte:element>
</svg>
{#snippet r(n)}
	<svelte:element this={n.t}></svelte:element>
	{#if n.next}
		{@render r(n.next)}
	{/if}
{/snippet}
<svg>
	<g>
		{@render r({ t: t, next: { t: 'u', next: null } })}
	</g>
</svg>
