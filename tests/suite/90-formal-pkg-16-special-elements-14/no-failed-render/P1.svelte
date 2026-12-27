<script>
	import { handler, promise } from './lib.js';
</script>

<svelte:boundary onerror={handler('h')}><svelte:boundary onerror={handler('h')} failed={false}>x{await promise('async', false, 'async')}</svelte:boundary></svelte:boundary>y
