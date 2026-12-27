<script>
	import { stores, api, reset } from './data.js';

	reset();
	const [a, b] = stores;
	let page = $state({ key: 'x' });
	api.key = (k) => (page.key = k);
	export const used = { api, stores };
	api.read = () => [$a, $b.x, $b.y.z, $b[page.key]];
</script>

<input type="checkbox" bind:indeterminate={$a} />
<input type="checkbox" bind:indeterminate={$b.x} />
<input type="checkbox" bind:indeterminate={$b.y.z} />
<input type="checkbox" bind:indeterminate={$b[page.key]} />
<i>{$a}</i><i>{$b.x}</i><i>{$b.y.z}</i><i>{$b[page.key]}</i>
