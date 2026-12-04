<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

{#if s==="a"}{#each s==="a"?["r"]:s==="b"?["u","u"]:["p","q","r"] as v0}q{"q"+v0}{:else}u{"p"+s}{/each}{:else}{#if s!=="c"}<xRay id="u" k={"r"+s}>p</xRay><my-el>q{"q"}</my-el>r{"r"}{:else}{s}<my-el><item>{s}</item></my-el>{/if}<box></box>{"p"}{/if}<xRay><my-el></my-el>{#if s!=="c"}{"r"+s}<xRay>p</xRay>{:else}{"u"+s}{/if}{#if s==="b"}<myEl data-x={"q"} id="q"><myEl k="r" data-x="q"><ns:leaf data-x={"p"}>r</ns:leaf>u{"p"}</myEl><item>q</item>q</myEl>u{"q"+s}{:else}q<box k="r" id={"u"+s}></box><myEl><ns:leaf data-x={"q"+s}>u<box Title="r"></box>r{"u"}</ns:leaf>{s}</myEl>{/if}</xRay>
