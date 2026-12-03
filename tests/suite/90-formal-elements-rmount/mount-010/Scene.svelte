<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("hi");
	export function set(v) {
		s = v;
	}
</script>

{#each ["b","x1"] as v0}{#if true}hi{"x1"+s}{:else}{/if}{"x1"+v0}{#each [] as v1}a{/each}{/each}<box id="hi">a{s}{#if false}{:else}x1{s}{/if}</box>
