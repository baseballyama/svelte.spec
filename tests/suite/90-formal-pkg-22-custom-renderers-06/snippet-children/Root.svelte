<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	import EnterA from './EnterA.svelte';
	import Leaf from './Leaf.svelte';
	enter("component Root");
</script>
<Dom><EnterA what="snippet children of Root" />{#snippet named()}<EnterA what="snippet named of Root" /><named><Leaf /></named>{/snippet}<row>x</row><Dom>{#snippet named()}<EnterA what="snippet named of Root" />deep{/snippet}</Dom></Dom>
