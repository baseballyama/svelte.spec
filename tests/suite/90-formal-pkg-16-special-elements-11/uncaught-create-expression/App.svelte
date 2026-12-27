<script>
	import { f } from './lib.svelte.js';
</script>

<p>p</p><svelte:boundary><svelte:boundary onerror={null} failed={false}><b>b</b><p>{#if true}{f('expression', { boom: ['expression!'] })}{/if}</p></svelte:boundary><u>u</u></svelte:boundary>
