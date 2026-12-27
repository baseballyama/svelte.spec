<script module>
	import { state } from './stores.js';
	function counter() {
		let count = $state(1);
		return {
			get count() {
				return count;
			},
			add: () => (count += 10)
		};
	}
	export { state };
</script>

<script>
	let {} = $props();
	const c = counter();
</script>

<button onclick={c.add}>{c.count}</button>
