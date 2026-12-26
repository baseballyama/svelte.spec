<script>
	import Switch from './Switch.svelte';
	import { flags } from './lib.svelte.js';
</script>

<Switch onclick={() => { console.log("passed"); }} onping={() => { console.log("flip"); flags.g0 = !flags.g0; }} />
