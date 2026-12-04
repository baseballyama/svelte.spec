<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

<myEl>{s}</myEl>{#if s!=="b"}r{"u"}{#key s}u{s}<my-el data-x={"q"+s}><myEl data-x="u">p{s}</myEl>q</my-el>{/key}{#each s==="a"?[]:s==="b"?["q"]:["u"] as v0}<box Title={"p"+s} data-x={s}>p</box>{#each s==="a"?[]:s==="b"?["q","p"]:["q","q"] as v1}u{"u"+v0}<ns:leaf><ns:leaf>p{"p"}</ns:leaf></ns:leaf>{:else}<my-el id={"q"+s}></my-el><xRay Title="p"><my-el id="r"></my-el></xRay>{/each}{#each s==="a"?["u","p","r"]:s==="b"?["q","r","u"]:[] as v1 (v1)}u{"r"}{/each}{:else}<myEl></myEl>{#if s==="a"}u{:else}<ns:leaf>{"q"+s}</ns:leaf><ns:leaf></ns:leaf>{s}{/if}{#if s==="b"}{:else}{/if}{/each}{:else}{#each s==="a"?["u","r","p"]:s==="b"?["u","p","r"]:["r","q","p"] as v0 (v0)}{#key s==="a"}<box Title="u"></box><box Title={v0}>{v0}</box>{/key}{/each}{/if}{#if s!=="a"}{#if s!=="b"}<myEl k={s} data-x={s}>{s}</myEl>{:else}<box Title="u"><ns:leaf id="p">{"r"+s}</ns:leaf><xRay id={s} k={"q"+s}></xRay><ns:leaf data-x="u" Title={"p"}></ns:leaf></box>{/if}{:else}{#each s==="a"?["q"]:s==="b"?["q","p"]:["q","r"] as v0 (v0)}u{/each}u<ns:leaf k={"u"+s}><xRay>{s}<xRay data-x={s}>r</xRay></xRay></ns:leaf>{/if}
