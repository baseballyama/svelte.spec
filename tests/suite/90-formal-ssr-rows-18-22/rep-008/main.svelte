<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "a" } = $props();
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

{#each s==="a"?[]:s==="b"?[]:["p","q","u"] as v0}{#key s}u{w}{/key}{#if s==="a"}u<div><section onx={h}></section>{w}</div><link href="p" onx={h} />{:else}{"q"+s}{/if}{:else}u{/each}{#each s==="a"?["q","r"]:s==="b"?["q"]:["r","p"] as v0 (v0)}{#if s==="c"}q{"q"+w}<section title={v0} src={"q"+s}>p{w}</section>{"p"+w}{:else}{"u"}<b>p{w}</b>{/if}{/each}{#key s}{#if s!=="a"}{:else}{/if}<div src={"u"+w}>{w}</div>{/key}
