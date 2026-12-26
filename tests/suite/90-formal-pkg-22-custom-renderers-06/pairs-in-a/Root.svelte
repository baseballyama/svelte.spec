<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import EnterA from './EnterA.svelte';
	import Gdom from './Gdom.svelte';
	import Ge from './Ge.svelte';
	import Gh from './Gh.svelte';
	import Gn from './Gn.svelte';
	import Gz from './Gz.svelte';
	enter("component Root");
</script>
<box><Gdom /></box><Gdom /><box><Ge /></box><Ge /><box><Gh /></box><Gh /><box><Gn /></box><Gn /><box><Gz /></box><Gz />{#snippet failed()}<EnterA what="snippet failed of Root" /><failed></failed>{/snippet}
