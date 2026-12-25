<script module>
	import state from './state.js';

	let count = $state(0);
	export const store = state;
</script>

<button onclick={() => (count += 1)}>{count}</button>
