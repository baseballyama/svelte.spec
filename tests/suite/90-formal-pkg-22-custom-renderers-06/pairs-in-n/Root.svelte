<svelte:options customRenderer="./n.js" />
<script>
	import { enter, handled } from './record.js';
	import EnterN from './EnterN.svelte';
	import Ga from './Ga.svelte';
	import Gdom from './Gdom.svelte';
	import Ge from './Ge.svelte';
	import Gh from './Gh.svelte';
	import Gz from './Gz.svelte';
	enter("component Root");
</script>
<box><Ga /></box><Ga /><box><Ge /></box><Ge /><box><Gz /></box><Gz /><svelte:boundary failed={failed} onerror={handled("for dom")}>content<Gdom />more</svelte:boundary><svelte:boundary failed={failed} onerror={handled("for h")}>content<Gh />more</svelte:boundary>{#snippet failed()}<EnterN what="snippet failed of Root" /><failed></failed>{/snippet}
