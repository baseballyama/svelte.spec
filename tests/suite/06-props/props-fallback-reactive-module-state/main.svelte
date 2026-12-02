<script>
	import Child from './Child.svelte';
	import { toggle_translation } from './translations.svelte.js';
</script>

<Child />
<button onclick={() => toggle_translation()}>change</button>
