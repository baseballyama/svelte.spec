<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'a'} use:act={'b'}></div>
	<div>
		<div>
			<div use:act={'f'}>
				<div {@attach att('c')} {@attach att('d')}></div>
				<svelte:element this={'div'} use:act={'e'}></svelte:element>
			</div>
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
