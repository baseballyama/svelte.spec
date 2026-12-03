<script>
	import { act, att } from './directives.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'l'} {@attach att('m')}>
		<svelte:element this={'div'} use:act={'h'}>
			<div {@attach att('c')} use:act={'d'}>
				<div {@attach att('a')} use:act={'b'}></div>
				<div></div>
			</div>
			<div use:act={'f'} {@attach att('g')}>
				<div use:act={'e'}></div>
			</div>
		</svelte:element>
		<div>
			<C1 />
			<C2 />
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
