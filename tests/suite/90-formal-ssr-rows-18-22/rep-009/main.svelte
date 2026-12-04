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

<div srcset={"q"+s} id={w}>u<span srcset={w}>{"p"+s}{#key s}q{/key}</span>u</div>{#if s!=="b"}<link href={"r"+s} src={"p"+s} onx={h} />{#each s==="a"?["u","p"]:s==="b"?["q","r","p"]:[] as v0 (v0)}{#key s}{s}{/key}{#each s==="a"?["q"]:s==="b"?["r","p"]:["q"] as v1 (v1)}<section srcset={"q"+w}>p</section><b src={v1} onx={h}><div id={"u"+w} srcset={"q"+w}>p</div></b>{/each}<div title={"q"} src={"q"+s} onx={h}>p{s}</div>{/each}{:else}<em onx={h}>q{"q"+w}{#each s==="a"?["r","p","r"]:s==="b"?["r","u"]:["r","r","q"] as v0}{:else}<b>r{"q"+w}</b>r{/each}{#if s!=="b"}r{"p"+w}{:else}{w}<em id={s}></em>{/if}</em>{/if}
