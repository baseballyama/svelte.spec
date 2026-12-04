<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

{#if s==="a"}<myEl Title={s} k="p">{s}</myEl>{#each s==="a"?[]:s==="b"?["u","q"]:["u"] as v0 (v0)}{"r"}{/each}{:else}r{s}{#each s==="a"?["q","p","r"]:s==="b"?[]:["r"] as v0}p{v0}{:else}q{"r"+s}{/each}{/if}{#if s==="a"}{#if s!=="b"}q{s}{:else}{/if}{"u"}{:else}{#if s==="a"}{:else}{/if}{/if}<box id="u">{#key s}r{"r"+s}<item data-x={"r"} id={s}></item>q{"u"+s}{/key}{#each s==="a"?[]:s==="b"?["q","r"]:["p"] as v0 (v0)}{/each}</box>
