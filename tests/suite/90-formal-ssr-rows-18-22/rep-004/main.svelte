<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "c" } = $props();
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

{#key s==="c"}{#if s!=="a"}{#if s!=="a"}<div src={"u"} srcset={w}><em title={w} onx={h}></em></div>{:else}<span src={"u"+w}></span>{/if}{#if s!=="c"}{:else}q<link href={"q"+w} onx={h} />{/if}{:else}{#if s==="a"}<b onx={h}><div>p{s}</div>q{"u"}</b>p{s}{:else}u{s}{/if}{s}{/if}{s}{#each s==="a"?["q","r","q"]:s==="b"?["u","u"]:["p"] as v0}{#key s==="b"}{"p"+w}<span>q{s}</span><b id={s}>p{"p"+s}<link href={"q"+w} />r{"q"+w}</b>{/key}{#if s!=="c"}<div srcset={w} title="q" onx={h}></div>{v0}{:else}r{"p"}{/if}{:else}<section onx={h}>r</section>p{"q"}{/each}{/key}{#each s==="a"?["u","r"]:s==="b"?[]:[] as v0 (v0)}{#key s}{#each s==="a"?["r","q","p"]:s==="b"?["q","p","p"]:["r"] as v1}q{w}<em id={"q"}>u</em>{:else}{w}<link href="p" />{/each}u{"q"}{#each s==="a"?["u"]:s==="b"?["r"]:["q","u"] as v1 (v1)}{v1}<b id={w} src="p"><link href={w} /><span>r</span></b>{/each}{/key}{#if s!=="b"}u{"u"+w}{#if s!=="a"}p{s}{:else}u{/if}{:else}{#if s!=="c"}<link href={w} onx={h} /><div src={"p"+w} title="q" onx={h}></div>{:else}p<span title={"p"+s}>{"u"+s}<span onx={h}></span></span>{/if}{"u"+v0}{/if}{/each}{#key s==="c"}<link href={s} src={w} onx={h} /><section>{"r"}<div title={"p"+s}>{"u"+w}</div>{"r"}</section>{#each s==="a"?["r"]:s==="b"?["q","p","r"]:[] as v0}{#each s==="a"?["u","q","r"]:s==="b"?["r"]:["q","p"] as v1 (v1)}{"u"+v1}{/each}{:else}{#if s==="c"}r{w}<b><section onx={h}>q{"q"}<link href={w} onx={h} />q{"p"+s}</section><b src="r"><em srcset="p" title={s}>r{"r"+s}</em>u</b><section onx={h}>r{"p"+w}</section></b>{:else}{/if}{#each s==="a"?["r","r"]:s==="b"?["p","r","q"]:["p","r","p"] as v0}r{:else}<link href="q" />{/each}{#each s==="a"?["p","r"]:s==="b"?[]:["q","r"] as v0 (v0)}<div title="r" src={w}><link id={v0} href="r" />u</div>r<link href={"p"} id={"q"+s} />{/each}{/each}{/key}
