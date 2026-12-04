<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	// the server renders with the default value of w0; the test hydrates a copy of its HTML with another
	let { w0 = "b" } = $props();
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

<div src={"r"+w} id={"q"}>{#if s==="a"}{w}{#if s!=="a"}<b srcset={"r"} title={"u"}></b><link href={s} />q{:else}u{w}<em id={w}>r</em>{/if}{:else}{#each s==="a"?["q","p"]:s==="b"?["r","r","r"]:["u","q"] as v0}<b srcset={s} title={"q"+w}></b>{:else}q{"q"+w}{/each}{"p"}{/if}{#each s==="a"?["p","u"]:s==="b"?[]:[] as v0 (v0)}r{"r"+v0}{/each}{"u"+s}</div>
