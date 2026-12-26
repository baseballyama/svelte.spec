<script context="module">
	let shared = 0;

	export function set(v) {
		shared = v;
	}
</script>

<script>
	import { state } from './store.js';

	export let unused;
	let list = [[1, 2]];
	let sum = $state(0);
	let total;

	$: total = shared + 1;

	function f() {
		$: list;
	}
</script>

{#each list as [first, ...others]}
	<input bind:value={others[0]} />{first}
{/each}
<button on:click={f}>{sum} {total}</button>
