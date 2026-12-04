<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "c" } = $props();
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

<span title={"q"+w} srcset={"p"+s}><em srcset={"p"+w} onx={h}>{#key s==="a"}r{"r"}<em></em><em id={"p"+s} onx={h}><section title={"q"+w} id={"p"+s}></section></em>{/key}q{"r"+w}</em>{"u"+s}{#each s==="a"?["q","p"]:s==="b"?["u"]:["p"] as v0 (v0)}{#each s==="a"?["u","r","p"]:s==="b"?[]:["q","r"] as v1}{:else}u{/each}<section src={w} id={"r"+w}>{w}</section>{/each}</span>r
