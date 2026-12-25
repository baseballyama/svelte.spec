<svelte:options customRenderer="./a.js" />
<script>
	import InSvg from './InSvg.svelte';
	import InMath from './InMath.svelte';
	import InHtml from './InHtml.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
</script>
<InSvg /><InMath /><InHtml /><svg><InHtml /></svg>
