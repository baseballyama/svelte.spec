<svelte:options customRenderer="./e.js" />
<script>
	import { enter, handled } from './record.js';
	import EnterE from './EnterE.svelte';
	import Ga from './Ga.svelte';
	import Gdom from './Gdom.svelte';
	import Gh from './Gh.svelte';
	import Gn from './Gn.svelte';
	import Gz from './Gz.svelte';
	enter("component Root");
</script>
<box><Ga /></box><Ga /><box><Gz /></box><Gz /><svelte:boundary failed={failed} onerror={handled("for dom")}>content<Gdom />more</svelte:boundary><svelte:boundary failed={failed} onerror={handled("for h")}>content<Gh />more</svelte:boundary><svelte:boundary failed={failed} onerror={handled("for n")}>content<Gn />more</svelte:boundary>{#snippet failed()}<EnterE what="snippet failed of Root" /><failed></failed>{/snippet}
