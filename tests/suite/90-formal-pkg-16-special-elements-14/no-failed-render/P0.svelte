<script>
	import { fail, handler } from './lib.js';
</script>

<svelte:boundary onerror={handler('h')}><svelte:boundary onerror={handler('h')} failed={false}>x{fail('sync')}</svelte:boundary></svelte:boundary>y
