<script>
	import { callIt } from './lib.svelte.js';
	let { onclick } = $props();
</script>

<div id="c" onclick={() => { callIt(onclick); }}></div>
