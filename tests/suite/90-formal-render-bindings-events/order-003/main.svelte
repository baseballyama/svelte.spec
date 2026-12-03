<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(true);
</script>

{#if show}
	<div {@attach att('d')}>
		<div {@attach att('c')}>
			<div {@attach att('b')}>
				<C0 />
			</div>
		</div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
