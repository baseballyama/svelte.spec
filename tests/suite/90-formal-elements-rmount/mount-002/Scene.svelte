<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("hi");
	export function set(v) {
		s = v;
	}
</script>

{#each ["b","x1","hi"] as v0}<item Title={"b"+v0}>{#if true}{:else}{"hi"+v0}{/if}<my-el k="x1" data-x="a"></my-el></item>{/each}{#each ["hi"] as v0}<myEl>{#each [] as v1}{/each}{#if false}x1{v0}{:else}{/if}</myEl><ns:Leaf id={s}><ns:Leaf Title="b"></ns:Leaf><item data-x={s==="hi"?null:"b"} Title={"a"}>{"x1"}</item><a-B id="x1" k={"x1"}></a-B></ns:Leaf>{/each}x1
