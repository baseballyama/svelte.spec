<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("b");
	export function set(v) {
		s = v;
	}
</script>

{#if s!=="b"}{#each s==="a"?["u","q","p"]:s==="b"?["p"]:["p","r","u"] as v0 (v0)}q{"r"}{#if s!=="c"}<xRay k={s} data-x={"q"}>{"p"}</xRay>u{"u"+s}{:else}{/if}{/each}{:else}<ns:leaf><item><myEl><box k={"p"}>{s}<xRay data-x={s}></xRay></box>q</myEl>{"u"}</item>{#if s==="b"}{:else}{/if}{#each s==="a"?["q","q","q"]:s==="b"?["u"]:["q","u"] as v0}p{"q"}{:else}{"r"+s}{/each}</ns:leaf>{#each s==="a"?["r","p"]:s==="b"?["p","q","u"]:[] as v0}r{#each s==="a"?["u"]:s==="b"?["u","r","q"]:["p","q"] as v1 (v1)}{/each}{:else}{#if s==="c"}{:else}r{"q"+s}<ns:leaf data-x={s}></ns:leaf>{s}{/if}{#key s}{"r"+s}{/key}{/each}{/if}{#if s==="a"}q{:else}{#each s==="a"?["r","p","r"]:s==="b"?["q"]:["p","u"] as v0}{#key s}<ns:leaf>p{s}<item><item id={"q"+s}></item><myEl><my-el></my-el>{"p"+v0}</myEl></item></ns:leaf>q{"r"+s}{/key}u{s}{#each s==="a"?[]:s==="b"?["r","q","p"]:["p","u","q"] as v1 (v1)}{/each}{:else}<myEl Title={"r"+s} k="u"></myEl>{#if s!=="a"}{:else}{/if}{#if s!=="a"}{s}{:else}<my-el id={"r"+s} k={"r"}>{"r"+s}</my-el>{/if}{/each}{#if s==="a"}{#key s}u{"r"+s}{/key}{#if s!=="b"}{s}{:else}{s}{/if}{#key s==="c"}{/key}{:else}{#each s==="a"?[]:s==="b"?["q","q"]:["q"] as v0}p{"q"+s}{:else}<box>u</box><item>{"p"+s}</item>{/each}<xRay k={s} Title={"r"+s}>r<box Title={s} k="r"><xRay k="p">q{"q"+s}</xRay><xRay data-x={s} k="r"></xRay><box>u{s}</box></box></xRay>{/if}{#each s==="a"?["r","r"]:s==="b"?["p","q","r"]:["q","p","q"] as v0}{#if s!=="c"}<xRay>u{s}</xRay>{:else}p{"r"}{/if}{#if s==="b"}{"r"}{:else}{/if}q{:else}{#if s!=="c"}{:else}{/if}{/each}{/if}
