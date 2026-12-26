<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	import Leaf from './Leaf.svelte';
	let { tag, fns, children } = $props();
	$effect.pre(callback('pre p3'));
	$effect(callback('e3()', '~e3'));
</script>

<div {@attach fns.b5}>{@render children()}</div><svelte:element this={tag} use:fns.a6 {@attach fns.b6}><Leaf {fns} /></svelte:element>
