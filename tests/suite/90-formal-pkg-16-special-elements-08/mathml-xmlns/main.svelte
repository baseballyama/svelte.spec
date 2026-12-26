<script>
	import Child from './Child.svelte';
	let { t: t_, u: u_ } = $props();
	let t = $state.raw(t_);
	let u = $state.raw(u_);
	export function set(s) {
		({ t, u } = s);
	}
</script>

<svelte:element this={t} xmlns="http://www.w3.org/1998/Math/MathML">
	<svelte:element this={u}></svelte:element>
</svelte:element>
<div>
	<svelte:element this={t} xmlns="http://www.w3.org/1998/Math/MathML"></svelte:element>
</div>
<svg>
	<svelte:element this={t} xmlns="http://www.w3.org/1998/Math/MathML"></svelte:element>
	<foreignObject>
		<svelte:element this={u} xmlns="http://www.w3.org/1998/Math/MathML"></svelte:element>
	</foreignObject>
</svg>
<Child>
	<svelte:element this={t} xmlns="http://www.w3.org/1998/Math/MathML"></svelte:element>
</Child>
