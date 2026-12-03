<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('e')} use:act={'f'}>
		<div>
			<div use:act={'c'} use:act={'d'}>
				<div {@attach att('a')} {@attach att('b')}></div>
			</div>
		</div>
		<svelte:element this={'div'}>
			<div></div>
		</svelte:element>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
