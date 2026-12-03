<script>
	import { act, att } from './directives.js';
	import C2 from './C2.svelte';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('f')}>
		<C2 />
		<svelte:element this={'div'} use:act={'d'} use:act={'e'}></svelte:element>
	</div>
	<div>
		<div></div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
