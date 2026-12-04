<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "b" } = $props();
	let s = $state("c");
	let w = $state(w0);
	let calls = 0;
	function h() {
		calls++;
	}
	export function set(sv, wv) {
		s = sv;
		w = wv;
	}
	export const api = { hydrate, unmount, flushSync, Self, calls: () => calls };
</script>

{#each s==="a"?[]:s==="b"?[]:["u","q","r"] as v0 (v0)}q{"q"+v0}{#key s}<span src={"p"+v0} onx={h}>r{w}</span>{#if s==="c"}{"q"+s}{:else}u{"p"+s}<em src={v0}>{"r"+v0}<span></span></em>{/if}{#if s==="a"}<em srcset={"p"}><em onx={h}></em>u{"u"+w}</em>{:else}<link href="p" src={w} /><link href={v0} />{w}{/if}{/key}{/each}{#key s}{"q"}{#if s==="c"}{#each s==="a"?["r","q","q"]:s==="b"?["q","p","u"]:["u","u","p"] as v0}{"u"+s}<em srcset="u" onx={h}>p</em>{"p"+w}{:else}<span title={"r"+w} onx={h}></span>u{"p"+w}<section>{"r"+s}</section>{/each}{#key s==="c"}{/key}{:else}{#if s==="a"}<b onx={h}>q<div id={"u"+w} srcset={"r"+w}></div><div srcset={s}><span srcset={"u"+w}><em>{"r"+w}</em>r</span><div onx={h}><div>u</div><b id={s} onx={h}><b title="r"><section title={w} srcset={s}></section></b>p{"p"}</b>u</div><link href={"q"} /></div></b><em>p</em>{:else}{/if}{/if}{/key}
