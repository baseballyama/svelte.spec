<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'a'}></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
