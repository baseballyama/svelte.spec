<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, c, u, f, xs, fns } = $props();
	$effect(callback('e4()', '~e4'));
</script>

<svelte:element this={u} class:on={c}><b {@attach n % 2 ? fns.d55 : f} {@attach fns.d56} data-n={n}></b><b class:on={c}></b></svelte:element>{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{n}text<b {@attach fns.d61} use:fns.d62 data-n={n}></b>{/each}{#each xs as x (x)}<i {@attach fns.d63} {@attach fns.d64}>{x}</i><b {@attach fns.d65}></b>{/each}
