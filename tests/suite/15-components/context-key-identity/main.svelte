<script>
	import { setContext } from 'svelte';
	import { key } from './keys.js';
	import Child from './Child.svelte';
	setContext(key, 'object');
	setContext(1, 'number');
	setContext(NaN, 'nan');
</script>

<Child />
