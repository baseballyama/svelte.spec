<script>
	import { nodesOf } from './nodes.js';

	let s = $state("a");
	export function set(v) {
		s = v;
	}
	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

{#if s!=="c"}p{#each s==="a"?["r","p","q"]:s==="b"?["u","p","q"]:["q","u","p"] as v0 (v0)}q{"u"}{/each}{:else}u{"q"}{/if}{#each s==="a"?["q","u","u"]:s==="b"?["q","p"]:["u","r","p"] as v0}{#key s==="b"}<div id="p"><b id="r"><div data-x={"p"+s} title="u">{"r"+v0}<div data-x={"u"}>q</div></div><b data-x="u" k={"p"+v0}></b></b></div>u{s}{/key}{:else}{#if s!=="b"}{"r"}<div><span>p</span>{s}</div>{:else}r<section><span data-x={"p"} id="r"><div>q</div></span></section><section>u<div k="u" title={"q"}><div data-x="p" id={s}><span>{"p"+s}</span>r</div><span data-x={"p"+s}></span>p{s}</div>p{s}</section>{/if}{/each}
