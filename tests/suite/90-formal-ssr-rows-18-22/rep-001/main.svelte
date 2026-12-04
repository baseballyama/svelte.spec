<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "d" } = $props();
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

{#each s==="a"?[]:s==="b"?[]:["r","q"] as v0 (v0)}{"r"+w}{#each s==="a"?["p","r","q"]:s==="b"?["r"]:["u","p","r"] as v1}<span srcset={"r"} id={w} onx={h}></span><section srcset={v1} onx={h}>{w}</section><section title="r" onx={h}>{w}<section src={"r"+v1} id={v0} onx={h}></section></section>{:else}<b></b>{/each}{#each s==="a"?[]:s==="b"?["u"]:["r","q"] as v1 (v1)}p{w}<em><div srcset={"r"+w} src={"p"}>{"u"+w}<em title={"p"+w} onx={h}>p{w}<section src={"r"} title={"u"} onx={h}>u{s}<link id={w} href={v1} onx={h} />{"p"}</section><span id={"u"+v0} title={"q"}>q<link href={"q"+w} />{"u"}</span></em></div>p</em>{/each}{/each}
