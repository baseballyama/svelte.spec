<script>
	import { writable } from 'svelte/store';
	let store1 = writable('store');
	let store3 = undefined;
	let store4 = null;
	let name = $derived($store1);
	let undefined_value = $derived($store3);
	let null_value = $derived($store4);
</script>

<h1>{name} {String(undefined_value)} {String(null_value)}</h1>
