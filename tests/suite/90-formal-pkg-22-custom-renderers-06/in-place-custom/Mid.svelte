<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Leaf from './Leaf.svelte';
	enter("component Mid");
</script>
<Leaf /><mid><Leaf /></mid>
