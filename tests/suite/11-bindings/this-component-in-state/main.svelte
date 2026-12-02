<script>
	import Child from './Child.svelte';
	import { items } from './data.js';
	const components = $state({});
</script>

<Child bind:this={components.first} />
<output>{components.first ? String(components.first.myArr === items) : 'unset'}</output>
