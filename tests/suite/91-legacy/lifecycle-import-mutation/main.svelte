<script>
	import { afterUpdate, beforeUpdate } from 'svelte';
	import { data } from './data.js';

	data.n = 1;
	let local = { n: 1 };
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<button on:click={() => (data.n += 1)}>{data.n}</button>
<button on:click={() => (local.n += 1)}>{local.n}</button>
