<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'u'} {@attach att('v')}>
		<svelte:element this={'div'} use:act={'h'} use:act={'i'}>
			<div {@attach att('a')} use:act={'b'}>
				<div></div>
				<div></div>
			</div>
			<C0 />
		</svelte:element>
		<div use:act={'s'} {@attach att('t')}>
			<div use:act={'m'} {@attach att('n')}>
				<div {@attach att('j')}></div>
				<div use:act={'k'} {@attach att('l')}></div>
			</div>
			<div use:act={'q'} use:act={'r'}>
				<div use:act={'o'} {@attach att('p')}></div>
			</div>
		</div>
	</div>
	<svelte:element this={'div'} {@attach att('w')} {@attach att('x')}></svelte:element>
{/if}
<button onclick={() => (show = false)}>hide</button>
