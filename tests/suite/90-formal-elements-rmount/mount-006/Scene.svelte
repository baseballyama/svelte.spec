<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("x1");
	export function set(v) {
		s = v;
	}
</script>

{s}{#if true}<item k="x1">b</item>{"a"+s}{:else}<box Title={s==="x1"?null:"x1"}></box>{/if}
