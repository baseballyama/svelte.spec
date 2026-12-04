<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

{#key s==="a"}{"u"+s}{/key}{#if s==="c"}<myEl k="q">{#key s}p{s}{/key}<myEl></myEl>q</myEl>{#each s==="a"?["p","r","r"]:s==="b"?[]:["p"] as v0}{#each s==="a"?[]:s==="b"?["u","r","p"]:[] as v1 (v1)}<ns:leaf Title="p" k="q"><my-el><ns:leaf id="r" Title="r">{"r"+s}</ns:leaf></my-el><myEl Title={s} id="p">p</myEl>{"r"}</ns:leaf>r{"u"}{/each}{#each s==="a"?[]:s==="b"?[]:["p"] as v1}p{:else}r{/each}{:else}{#key s}q{/key}{#if s!=="c"}{s}{:else}r{"p"+s}{/if}{/each}q{:else}{#if s==="a"}{#each s==="a"?[]:s==="b"?[]:[] as v0 (v0)}r{"q"}{/each}{#each s==="a"?[]:s==="b"?["p","p"]:["u","p"] as v0}r<my-el id="p" data-x={v0}>r</my-el>{:else}q{s}{/each}{:else}r{"u"+s}{#if s==="c"}<box data-x={"q"+s} k={s}>u</box>{:else}<xRay data-x={s}></xRay>{/if}{/if}{/if}{#each s==="a"?["r","q"]:s==="b"?["u","p"]:["r","p"] as v0 (v0)}{#if s==="b"}{#if s!=="a"}u{:else}{s}{/if}{#each s==="a"?[]:s==="b"?["p","q","q"]:["r"] as v1}p{"p"}{:else}q{"r"}{/each}{#each s==="a"?[]:s==="b"?["u"]:["q","p"] as v1 (v1)}{/each}{:else}{#each s==="a"?["r"]:s==="b"?[]:["r","u"] as v1 (v1)}{/each}q{/if}{/each}
