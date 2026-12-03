<script>
	import { act, att } from './directives.js';
	let show = $state(true);
</script>

{#if show}
	<div use:act={'b'}>
		<div>
			<div {@attach att('a')}></div>
		</div>
	</div>
	<div>
		<div></div>
	</div>
{/if}
<button onclick={() => (show = false)}>hide</button>
