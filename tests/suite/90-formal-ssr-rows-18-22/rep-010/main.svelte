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

<link src={s} href={w} />q{"q"+w}{#if s!=="c"}{#if s!=="b"}q{#key s}<div></div>{/key}{#key s}<div onx={h}>r</div>q{/key}{:else}{#if s!=="c"}q{:else}{/if}{/if}{:else}u{/if}
