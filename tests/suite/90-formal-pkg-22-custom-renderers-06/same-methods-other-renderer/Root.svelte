<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Other from './Other.svelte';
	import Same from './Same.svelte';
	enter("component Root");
</script>
<Other /><Same />
