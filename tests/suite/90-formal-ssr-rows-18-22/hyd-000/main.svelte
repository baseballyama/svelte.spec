<script>
	import { nodesOf } from './nodes.js';

	let s = $state("c");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{s}{#if s==="c"}{#each s==="a"?["p","u","r"]:s==="b"?[]:["u","r","q"] as v0 (v0)}{#each s==="a"?[]:s==="b"?[]:["p","r","q"] as v1}<span k={"r"+v0}>q{"u"+v0}<span id="q"></span>{"p"}</span>{:else}q{"u"+v0}<b title={v0}></b><section id={s} k="u"></section>{/each}{#key s==="b"}<em>p{s}<em id="r"></em></em>q{"p"+v0}{/key}{#each s==="a"?[]:s==="b"?[]:["r","q"] as v1}{"r"+s}{:else}p{"u"+v0}{/each}{/each}{#each s==="a"?["q","r","p"]:s==="b"?["r"]:["r","u"] as v0 (v0)}<section id={s} data-x={"q"}></section>{/each}{:else}<b>{#if s!=="a"}p{"r"+s}<b id={"q"} data-x="r">p</b>{"q"+s}{:else}{"r"+s}<b data-x={s}>{"r"+s}</b><section data-x={"r"}>q</section>{/if}<em id="p">q{"q"+s}</em></b><section title={"u"+s}>{"u"+s}<span></span></section>{/if}
