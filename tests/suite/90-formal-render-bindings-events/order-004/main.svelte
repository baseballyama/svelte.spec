<script>
	import { act, att } from './directives.js';
	import C1 from './C1.svelte';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('a')} {@attach att('b')}></div>
	<div use:act={'i'} {@attach att('j')}>
		<C1 />
		<div use:act={'g'} use:act={'h'}>
			<svelte:element this={'div'} use:act={'e'}></svelte:element>
			<svelte:element this={'div'}>
				<div {@attach att('f')}></div>
				<div></div>
			</svelte:element>
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
