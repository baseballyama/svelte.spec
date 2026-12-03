<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'g'} use:act={'h'}>
		<div>
			<div use:act={'a'}></div>
			<div use:act={'d'} {@attach att('e')}>
				<div {@attach att('b')}></div>
				<C0 />
			</div>
		</div>
		<div {@attach att('f')}></div>
	</div>
	<div>
		<div {@attach att('j')}>
			<C1 />
		</div>
		<div>
			<div use:act={'m'}>
				<div use:act={'k'} {@attach att('l')}></div>
			</div>
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
