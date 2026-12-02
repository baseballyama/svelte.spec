<script>
	import Child from './Child.svelte';
	import { Named } from './Child.svelte';
	import Mod from './mod.svelte.js';
	function make(el) {
		new Child({ 'target': el });
		new Child({ target: el }, 1);
		new Named({ target: el });
		new Mod({ target: el });
		new Child();
	}
</script>

<div use:make></div>
