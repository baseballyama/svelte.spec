<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("c");
	export function set(v) {
		s = v;
	}
</script>

<ns:leaf>{#each s==="a"?["q","u"]:s==="b"?["p"]:["p","q"] as v0}q{:else}p<myEl k={"p"+s}></myEl>{/each}<ns:leaf>u{"u"}<xRay></xRay><myEl Title="u"><xRay id={"r"+s}></xRay>u</myEl></ns:leaf></ns:leaf>{#key s==="c"}<myEl>q<ns:leaf id="p" data-x={"q"}>{"r"+s}</ns:leaf></myEl>{/key}<ns:leaf>{#key s}<myEl k="q" id={"r"+s}>u{"u"}<ns:leaf>p</ns:leaf><ns:leaf>{s}</ns:leaf></myEl><myEl Title={"p"}>{"r"}</myEl>u{/key}<my-el id={s} k="q"><myEl></myEl><xRay k={"p"+s} Title={"u"+s}></xRay></my-el></ns:leaf>
