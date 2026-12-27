<script>
	import Child from './Child.svelte';
	import { stores, api, reset } from './data.js';

	reset();
	const [a, b] = stores;
	let page = $state({ key: 'x' });
	api.key = (k) => (page.key = k);
	export const used = { api, stores };
</script>

<Child bind:p={$a} bind:q={$b.x} bind:r={$b.y.z} bind:s={$b[page.key]} />
<i>{$a}</i><i>{$b.x}</i><i>{$b.y.z}</i><i>{$b[page.key]}</i>
