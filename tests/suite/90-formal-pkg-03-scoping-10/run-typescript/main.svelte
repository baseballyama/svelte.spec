<script module lang="ts">
	import { state, derived } from './stores.js';
	let count: number = $state<number>(1);
	const same = $derived<number>(count) as number;
	export { state, derived };
</script>

<button onclick={() => (count += 10)}>{count}, {same}</button>
