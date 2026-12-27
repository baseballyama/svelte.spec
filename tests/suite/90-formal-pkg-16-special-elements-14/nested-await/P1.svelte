<script>
	import { called, promise } from './lib.js';
</script>

<svelte:boundary>gone<svelte:boundary><b>{await promise('x', true, 'x')}</b></svelte:boundary>{#snippet failed(v144, v145)}<i>invalid {v144} {called(v145)}</i>{/snippet}</svelte:boundary>
