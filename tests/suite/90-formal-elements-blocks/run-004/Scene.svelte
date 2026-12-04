<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

{#key s}{#each s==="a"?["q","u"]:s==="b"?["p"]:[] as v0 (v0)}u{/each}{#if s!=="b"}q{"u"+s}<my-el k="q" Title="r"></my-el>{:else}{/if}{#each s==="a"?["q","u"]:s==="b"?[]:["u","q"] as v0 (v0)}<ns:leaf k={"u"}>r{"r"+v0}</ns:leaf>{"r"}<item k={"p"+s} Title={s}>r{"u"+v0}</item>{/each}{/key}{#if s!=="c"}<box>{s}</box>{#if s==="c"}<xRay><xRay k="u"><xRay Title="q">{"q"}</xRay><item Title="r">{"p"}<ns:leaf>u{"u"}<my-el data-x="r"><item><xRay>q{"r"+s}<my-el id="p"></my-el></xRay></item></my-el><item></item></ns:leaf><myEl Title="q" data-x="r"></myEl></item></xRay>u{"u"}</xRay>{:else}{s}<box>p</box>{/if}{"p"}{:else}<box id="p"><box k={"u"} Title={"u"}>p{"q"+s}</box>{"q"}</box>{/if}
