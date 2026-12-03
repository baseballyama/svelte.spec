<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'j'} use:act={'k'}>
		<div>
			<div use:act={'d'} {@attach att('e')}>
				<C0 />
				<div {@attach att('b')} use:act={'c'}></div>
			</div>
			<div {@attach att('h')}>
				<div use:act={'f'} use:act={'g'}></div>
			</div>
		</div>
		<div use:act={'i'}>
			<div></div>
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
