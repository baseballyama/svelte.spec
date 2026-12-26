<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import EnterH from './EnterH.svelte';
	import Ga from './Ga.svelte';
	import Gdom from './Gdom.svelte';
	import Ge from './Ge.svelte';
	import Gn from './Gn.svelte';
	import Gz from './Gz.svelte';
	enter("component Root");
</script>
<box><Gdom /></box><Gdom /><box><Ga /></box><Ga /><box><Ge /></box><Ge /><box><Gn /></box><Gn /><box><Gz /></box><Gz />{#snippet failed()}<EnterH what="snippet failed of Root" /><failed></failed>{/snippet}
