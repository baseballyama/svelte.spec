<script>
	import Scene from './Scene.svelte';
	import { hit, key } from './events.js';
	import { state } from './state.svelte.js';
</script>
<div use:key={4} onclick={hit(41)} onclickcapture={hit(42)}><div use:key={5} onclick={hit(51)}></div><Scene /></div>
