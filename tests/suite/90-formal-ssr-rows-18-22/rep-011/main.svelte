<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "a" } = $props();
	let s = $state("b");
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

{"r"+s}{#if s!=="c"}{#if s==="b"}{#each s==="a"?["u","p","u"]:s==="b"?["u"]:["r","u"] as v0}{:else}u{/each}{#key s}<span><div title={"q"+s} srcset={"u"}>p{w}</div><link href={w} onx={h} /></span><em title="u" srcset="u">r</em><div title="q"></div>{/key}{:else}{#key s==="a"}<em src={"u"+s}>r{w}<em>{"q"+w}</em></em>u{s}{/key}{/if}<span onx={h}>p</span>{:else}{#if s!=="a"}<b src={"q"} onx={h}>u</b>{#each s==="a"?[]:s==="b"?["p","u"]:["p","u","q"] as v0}<em src={"u"+w} title={w}></em><link href={"r"} id={"r"+s} onx={h} />{:else}<div srcset={w} title={s} onx={h}>u</div>{/each}<link href={s} onx={h} />{:else}{#if s==="b"}{:else}q{w}{/if}<span srcset={"r"+s}><em onx={h}><section src={w} srcset="u">u</section></em><b srcset={s}></b>{"q"}</span>{#if s!=="c"}p{:else}<em src="u"></em>{/if}{/if}<em srcset={"q"}>{#each s==="a"?["q","u"]:s==="b"?["u","q"]:["p","u","r"] as v0 (v0)}p{w}{/each}{#each s==="a"?[]:s==="b"?["u"]:[] as v0 (v0)}q{v0}{/each}</em>{#each s==="a"?["r","u"]:s==="b"?["u"]:[] as v0}{w}{:else}q{"u"+s}{#key s==="c"}<b title={"q"+s}></b><b onx={h}></b>q{/key}<em srcset={"q"+w}>q{"u"+w}</em>{/each}{/if}
