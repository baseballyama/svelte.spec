<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('a')} {@attach att('b')}></div>
	<div use:act={'c'}></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
