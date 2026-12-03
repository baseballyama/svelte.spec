<script>
	import { act, att } from './directives.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('m')} {@attach att('n')}>
		<div>
			<svelte:element this={'div'} {@attach att('c')}>
				<div {@attach att('a')} {@attach att('b')}></div>
			</svelte:element>
			<div {@attach att('d')} use:act={'e'}></div>
		</div>
		<div {@attach att('k')} use:act={'l'}>
			<C1 />
			<div use:act={'j'}>
				<C2 />
			</div>
		</div>
	</div>
	<svelte:element this={'div'}></svelte:element>
{/if}
<button onclick={() => (show = false)}>hide</button>
