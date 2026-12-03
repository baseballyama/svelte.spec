<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<svelte:element this={'div'}>
		<div>
			<div {@attach att('b')} use:act={'c'}>
				<div use:act={'a'}></div>
				<div></div>
			</div>
		</div>
	</svelte:element>
{/if}
<button onclick={() => (show = false)}>hide</button>
