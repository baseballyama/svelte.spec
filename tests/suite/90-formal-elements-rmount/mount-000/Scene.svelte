<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("b");
	export function set(v) {
		s = v;
	}
</script>

<xRay Title={s}>b{s}</xRay>{"x1"}
