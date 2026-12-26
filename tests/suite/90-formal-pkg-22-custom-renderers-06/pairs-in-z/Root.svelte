<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import EnterZ from './EnterZ.svelte';
	import Ga from './Ga.svelte';
	import Gdom from './Gdom.svelte';
	import Ge from './Ge.svelte';
	import Gh from './Gh.svelte';
	import Gn from './Gn.svelte';
	enter("component Root");
</script>
<box><Gdom /></box><Gdom /><box><Ga /></box><Ga /><box><Ge /></box><Ge /><box><Gh /></box><Gh /><box><Gn /></box><Gn />{#snippet failed()}<EnterZ what="snippet failed of Root" /><failed></failed>{/snippet}
