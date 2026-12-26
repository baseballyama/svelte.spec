<script>
	let { t: t_ } = $props();
	let t = $state.raw(t_);
	export function set(s) {
		({ t } = s);
	}
</script>

<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
<svelte:element this={t} xmlns="http://www.w3.org/1998/Math/MathML"></svelte:element>
<svelte:element this={t} xmlns="other"></svelte:element>
<math>
	<svelte:element this={t}></svelte:element>
</math>
<svg>
	<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
</svg>
