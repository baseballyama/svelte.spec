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

{#each s==="a"?["u","q","r"]:s==="b"?["p"]:["q","p"] as v0 (v0)}{#key s==="a"}{#if s==="b"}{:else}p{/if}{#each s==="a"?[]:s==="b"?[]:[] as v1 (v1)}u{"p"+s}<span onx={h}>q<b onx={h}>r{w}</b></span>{/each}{/key}{#if s!=="c"}{"r"+w}{#each s==="a"?[]:s==="b"?["r","u","p"]:[] as v1 (v1)}p{/each}{:else}<div onx={h}><div srcset={w}></div>q</div>{/if}<em srcset="q" src={s} onx={h}>{#each s==="a"?["p"]:s==="b"?["u"]:["q","p","u"] as v1 (v1)}<em id={"u"+v0} src={"q"}></em>q{v1}{/each}{#key s}{"p"}{/key}</em>{/each}{#each s==="a"?["u","u","q"]:s==="b"?[]:["r"] as v0}{#each s==="a"?["p","u","q"]:s==="b"?["r"]:["u","r"] as v1 (v1)}{#if s==="a"}<link href={s} />{:else}{"u"+v1}<link href={"r"+v0} />{/if}{/each}{:else}{#if s==="b"}{#each s==="a"?[]:s==="b"?[]:["u","q","r"] as v0}p{:else}r{w}<div srcset={"r"+s} onx={h}>r</div>{/each}p{:else}{#if s!=="a"}r{"u"+w}<link href="u" onx={h} />r{"r"+s}{:else}<section srcset={"q"} id={w} onx={h}></section>{"p"+w}{/if}p{/if}{/each}
