<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<svelte:element this={'div'}>
		<svelte:element this={'div'}>
			<div use:act={'c'} use:act={'d'}>
				<svelte:element this={'div'} use:act={'a'} {@attach att('b')}></svelte:element>
				<div></div>
			</div>
			<div></div>
		</svelte:element>
	</svelte:element>
	<div use:act={'e'} {@attach att('f')}></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
