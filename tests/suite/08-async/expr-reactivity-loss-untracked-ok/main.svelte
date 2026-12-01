<script>
	import { untrack } from 'svelte';

	let a = $state(1);
	let b = $state(10);

	async function sum(a, b) {
		return (await a) + b;
	}

	async function sum_untracked() {
		return (await a) + untrack(() => b);
	}
</script>

<p>{await sum(a, b)} {await sum_untracked()}</p>
