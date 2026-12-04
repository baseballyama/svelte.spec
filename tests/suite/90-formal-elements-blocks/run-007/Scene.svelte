<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("c");
	export function set(v) {
		s = v;
	}
</script>

<myEl k="u">{#if s==="c"}{#key s==="a"}<item k="r">{s}<my-el id="u" k="q"><box id={"q"}><box data-x="q"><item><box id="p" data-x={"p"+s}><myEl data-x={"q"}></myEl><box id="r" Title="r"><item k="u">q<box k={"r"}></box>{s}</item></box></box>q{s}<xRay Title={"u"+s} id="p"><myEl k={"q"}><box k="p">{"r"+s}</box><my-el data-x="r"><my-el k={"p"}></my-el></my-el><box>u</box></myEl>r{"q"}</xRay></item><ns:leaf data-x="q">r{"r"+s}<item id={s} Title={s}><myEl></myEl></item></ns:leaf></box><xRay id="p">q</xRay></box>u</my-el><ns:leaf Title={s} k="q"><ns:leaf><item data-x={s} k={s}><my-el Title={"p"} k={"u"+s}>{"q"+s}<box><my-el>{s}</my-el></box></my-el>u{s}</item>u{"p"+s}</ns:leaf><my-el></my-el></ns:leaf></item>{/key}<ns:leaf data-x="u" k={s}>u{"r"+s}</ns:leaf>{:else}{#key s==="a"}{/key}{s}{/if}</myEl>
