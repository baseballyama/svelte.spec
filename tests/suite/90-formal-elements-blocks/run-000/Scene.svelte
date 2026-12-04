<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("c");
	export function set(v) {
		s = v;
	}
</script>

<xRay id={"u"+s}>{#if s!=="a"}{#key s==="a"}r{"r"}<box Title={"u"}></box>{/key}{#key s}<item><box id="u"></box>q{s}</item>{"p"+s}<item>r</item>{/key}{:else}{#each s==="a"?["p","q"]:s==="b"?["r"]:["u","p","r"] as v0 (v0)}u<myEl k="p" data-x={"u"}>q{"p"+v0}<myEl Title={"r"+v0}><myEl Title="r">{"p"+s}</myEl>p<myEl Title={"r"+s}></myEl></myEl></myEl>{/each}{/if}</xRay>{#each s==="a"?["p","u","q"]:s==="b"?["u"]:["p","r"] as v0 (v0)}<my-el Title="u">{#each s==="a"?[]:s==="b"?["u","q","p"]:[] as v1}<item id={"r"+v0} k="r"></item>{s}{:else}<ns:leaf><ns:leaf id="q"></ns:leaf>u{"u"}</ns:leaf>{/each}<box id="q" data-x={v0}>r{"p"+v0}<my-el data-x="q"><ns:leaf id="r" k="p"><box></box><myEl data-x={"u"}>u<xRay Title="r" data-x="u">{s}<xRay id={"p"}><my-el k="p"></my-el></xRay>q{"p"+v0}</xRay><myEl></myEl></myEl>{s}</ns:leaf></my-el><myEl>r</myEl></box></my-el>{#each s==="a"?["u","p"]:s==="b"?[]:[] as v1}u{"u"}{:else}{#each s==="a"?["p"]:s==="b"?["r","p"]:["q","u"] as v1 (v1)}{/each}{/each}<myEl k={"u"+v0} id={"u"+s}><myEl Title={"p"+s}><box>r{"r"+v0}</box>r{v0}</myEl>{#each s==="a"?["u","r"]:s==="b"?["p"]:["q","q","u"] as v1}u{:else}<myEl>{"q"}</myEl><item><xRay data-x="r">r{"q"+s}</xRay><ns:leaf id={"p"}><xRay id={"u"+v0}></xRay></ns:leaf></item><box></box>{/each}</myEl>{/each}
