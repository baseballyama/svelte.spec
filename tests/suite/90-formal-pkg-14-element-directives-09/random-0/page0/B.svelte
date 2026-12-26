<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, f, xs, fns, children } = $props();
	$effect(callback('e4()', '~e4'));
</script>

{#each xs as x (x)}<i {@attach c && fns.d33} class:on={c}>{x}</i><b {@attach c && fns.d34} class:on={c}></b>text{/each}{@render children()}<div {@attach n % 2 ? fns.d36 : f}>texttext</div>
