<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "e" } = $props();
	let s = $state("a");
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

<em title={"u"+w}><div title={w} id={"q"}>q{s}</div>{#if s==="b"}{:else}<em><b>p{"r"+s}</b>r{"p"}</em>{/if}{#each s==="a"?["u"]:s==="b"?["r"]:["u","q","p"] as v0}p<b id={"u"} srcset={w} onx={h}>q{"p"+w}</b>{:else}p{"r"+s}{/each}</em>{#each s==="a"?["r","u"]:s==="b"?["r"]:["p","q","u"] as v0 (v0)}<b>{w}</b><div onx={h}>r</div>{#if s==="b"}<link href={"p"+v0} src={w} /><section title={"q"+w} src={v0}></section>{:else}{"u"+s}<link href={w} onx={h} />u{"r"+s}{/if}{/each}{#each s==="a"?["r"]:s==="b"?["u","u"]:["u","r"] as v0}{#if s!=="a"}<em title={"u"+w}></em>{"r"+s}{:else}{/if}{#if s!=="b"}p{"r"}{:else}<em onx={h}>q{w}</em>{/if}{:else}{#each s==="a"?["q","p"]:s==="b"?["q"]:["q","p","r"] as v0 (v0)}u{/each}{/each}
