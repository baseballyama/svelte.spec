<script>
	let { t: t_, n: n_, k: k_, c: c_ } = $props();
	let t = $state.raw(t_);
	let n = $state.raw(n_);
	let k = $state.raw(k_);
	let c = $state.raw(c_);
	export function set(s) {
		({ t, n, k, c } = s);
	}
</script>

<svelte:element this={t} xmlns={n}></svelte:element>
{#key k}
	<svelte:element this={'p'} xmlns={n}></svelte:element>
{/key}
{#if c}
	<svelte:element this={'p'} xmlns={n}></svelte:element>
{/if}
<svg>
	<svelte:element this={t} xmlns={n}>
		<svelte:element this={'g'}></svelte:element>
	</svelte:element>
</svg>
