<script>
	import Child from './Child.svelte';
	import * as ns from './Child.svelte';
	import Other from './other.js';
	new ns.default({ target: document.body });
	new Other({ target: document.body });
	new Child({ props: {} });
</script>
