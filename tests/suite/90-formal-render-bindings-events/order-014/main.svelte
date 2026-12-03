<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('g')}>
		<div use:act={'b'}>
			<C0 />
		</div>
		<C1 />
	</div>
	<div></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
