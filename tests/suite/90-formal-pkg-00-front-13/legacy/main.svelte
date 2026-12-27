<script context="module">
	let shared = 0;
	let constant = 1;

	export function set(v) {
		shared = v;
	}
</script>

<script>
	export let unused, second, used;
	export const readable = 1;
	let list = [[1, 2]];
	let total, sum;

	$: total = shared + shared + constant;
	$: sum = shared + total;

	if (list) {
		$: list;
	}
	function f() {
		$: list;
	}
	// svelte-ignore export_let_unused
	export let third;
</script>

{#each list as [first, ...others]}
	<input bind:value={others[0]} /><input bind:value={others[1]} /><input bind:value={first} />
{/each}
<button on:click={f} on:focus={f}>{sum} {total} {used}</button>
