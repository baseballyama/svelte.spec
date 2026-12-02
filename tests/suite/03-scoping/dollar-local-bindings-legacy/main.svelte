<script>
	import { writable, derived } from 'svelte/store';
	const store = writable(1);
	function test(store) {
		return derived(store, ($store) => $store * 2);
	}
	function test2(store) {
		let $store = store;
		return $store;
	}
	const doubled = test(store);
</script>

<p>{$doubled} {test2('x')} {$store}</p>
<button onclick={(store) => {
	let $store = 'local';
	console.log($store);
}}>x</button>
