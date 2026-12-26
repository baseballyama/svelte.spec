<script>
	let { t: t_ } = $props();
	let t = $state.raw(t_);
	export function set(s) {
		({ t } = s);
	}
</script>

<svg>
	<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>
	<svelte:element this={t} xmlns="other"></svelte:element>
	<svelte:element this={t} xmlns=""></svelte:element>
	<svelte:element this={t} xmlns="http://www.w3.org/2000/svg/"></svelte:element>
	<svelte:element this={t} xmlns="HTTP://WWW.W3.ORG/2000/SVG"></svelte:element>
	<svelte:element this={t} xmlns=" http://www.w3.org/1998/Math/MathML"></svelte:element>
	<g>
		<svelte:element this={t} xmlns="http://www.w3.org/1999/xhtml">
			<svelte:element this={t}></svelte:element>
			<svelte:element this={t} xmlns="http://www.w3.org/2000/svg"></svelte:element>
		</svelte:element>
	</g>
</svg>
<svelte:element this={t} xmlns="other"></svelte:element>
