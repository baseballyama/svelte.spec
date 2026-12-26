<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	function plain() {}
	enter("component Root");
</script>
<A t={plain} />
