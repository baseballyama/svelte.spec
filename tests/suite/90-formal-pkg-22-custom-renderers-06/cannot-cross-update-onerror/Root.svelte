<script>
	import { enter, handled } from './record.js';
	import Bad from './Bad.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
<svelte:boundary onerror={handled("one")}>x<p><svelte:boundary>{#if state.first}<Bad />{/if}</svelte:boundary></p></svelte:boundary><svelte:boundary>stays<q>{#if state.second}1<Bad />{/if}</q></svelte:boundary>
