<script>
	import { hit, key } from './events.js';
	import { state } from './state.svelte.js';
</script>
<div use:key={3} onclick={hit(31)}>{#if state.s0}<div use:key={1} onclick={hit(11)} onclickcapture={hit(12)} onscroll={hit(13)}><button use:key={2} onclick={hit(21)} onscroll={hit(22)}></button></div>{/if}</div>
