<script>
	import { enter, handled } from './record.js';
	import EnterDom from './EnterDom.svelte';
	import Ga from './Ga.svelte';
	import Ge from './Ge.svelte';
	import Gh from './Gh.svelte';
	import Gn from './Gn.svelte';
	import Gz from './Gz.svelte';
	enter("component Root");
</script>
<box><Ga /></box><Ga /><box><Ge /></box><Ge /><box><Gz /></box><Gz /><svelte:boundary failed={failed} onerror={handled("for h")}>content<Gh />more</svelte:boundary><svelte:boundary failed={failed} onerror={handled("for n")}>content<Gn />more</svelte:boundary>{#snippet failed()}<EnterDom what="snippet failed of Root" /><failed></failed>{/snippet}
