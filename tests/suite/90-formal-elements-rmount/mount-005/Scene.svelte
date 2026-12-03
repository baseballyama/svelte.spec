<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("b");
	export function set(v) {
		s = v;
	}
</script>

{#if false}{#each [] as v0}x1{"b"+v0}{/each}<xRay k={s}>x1{"x1"+s}</xRay>{#each [] as v0}hi{"x1"}{/each}{:else}{#each ["b","a","a"] as v0}hi{"a"+s}{/each}b{"hi"+s}{/if}<item k={"hi"+s} data-x={"b"+s}>{#each ["x1"] as v0}b{/each}{#if false}{:else}a{/if}hi{"b"}</item><box><xRay id="a">a</xRay><a-B Title="a"></a-B></box>
