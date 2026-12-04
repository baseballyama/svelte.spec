<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

<item>{#each s==="a"?["q","p","u"]:s==="b"?["u"]:["p","r"] as v0}<my-el Title="u">r</my-el>{:else}{"r"}<box Title={s}>{"p"+s}<item data-x={s} id="u"><myEl id="u"></myEl><item Title={"q"+s} data-x={s}>{"r"}</item></item>q</box>{/each}{"u"+s}</item>
