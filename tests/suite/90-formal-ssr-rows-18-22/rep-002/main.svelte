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

{#key s==="b"}{#if s==="c"}r<span id={"q"+w} src={"r"} onx={h}></span>{:else}<section><span id={w} srcset={s} onx={h}>q</span></section>{/if}<section id={s} onx={h}>{"q"}<section src={"r"+w} onx={h}>p{w}</section></section>{/key}{#if s==="a"}{#if s==="b"}u{:else}<section>{"r"+w}<link href={"r"+s} />{s}</section>u{/if}<link href={s} />{:else}{#if s!=="b"}{"u"}{:else}r<div srcset={"u"+s} onx={h}>{"p"+s}</div>{/if}r{"u"+s}{/if}
