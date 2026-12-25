<script>
	let open_gate;
	let resolve;
	const gate = new Promise((r) => (open_gate = r));
	const second = new Promise((r) => (resolve = r));

	let s = $state('a');
	let count = $state(0);
</script>

<button onclick={() => open_gate()}>gate</button>
<button onclick={() => (s = 'b')}>s</button>
<button onclick={() => count++}>count</button>
<button onclick={() => resolve('second')}>resolve</button>

{#await gate then}
	<input bind:value={() => s, (v) => (s = v)} />
	<p>{await second} {count}</p>
{/await}
