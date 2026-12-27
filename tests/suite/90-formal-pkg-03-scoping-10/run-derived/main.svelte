<script module>
	import { state, derived } from './stores.js';
	let count = $state(1);
	const same = $derived(count);
	export { state, derived };
</script>

<button onclick={() => (count += 10)}>{count}, {same}</button>
