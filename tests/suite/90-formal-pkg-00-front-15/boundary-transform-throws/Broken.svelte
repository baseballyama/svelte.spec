<script>
	import { log, boom } from './helpers.js';
</script>

<p>lost{log('evaluated', '')}</p><svelte:head><meta name="lost" /></svelte:head>{boom('E')}
