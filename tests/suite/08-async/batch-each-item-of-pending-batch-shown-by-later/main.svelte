<script>
	let list = $state([0, 1]);
	let extra = $state(false);
	let label = $state('a');
	let gated = $state(false);
	let release;

	const items = $derived([...new Set(extra ? [...list, 2] : list)]);

	function gate() {
		return new Promise((resolve) => (release = () => resolve('done')));
	}
</script>

<button onclick={() => { extra = true; label = 'b'; gated = true; }}>pending update</button>
<button onclick={() => (list = [1, 0])}>reorder</button>
<button onclick={() => (list = [1, 0, 2])}>add</button>
<button onclick={() => release()}>resolve</button>
<output>{#each items as x (x)}<p>{x} {label}</p>{/each}</output>
{#if gated}<i>{await gate()}</i>{/if}
