<svelte:options customRenderer="./n.js" />
<script>
	import { enter } from './record.js';
	import EnterN from './EnterN.svelte';
	import Leaf from './Leaf.svelte';
	import Mid from './Mid.svelte';
	enter("component Root");
</script>
<Mid><EnterN what="snippet children of Root" />c<Leaf /></Mid><box><Mid s={null} /></box>
