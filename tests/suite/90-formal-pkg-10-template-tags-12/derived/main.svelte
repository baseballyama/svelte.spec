<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<p>{D}|{E}|{F}</p>{const D = $derived(log('D', E + m)), E = $derived.by(() => log('E', m === 2 ? n : m))}{let m = $state(1)}{let F = $derived(log('F', E !== 1))}{#each [1, 2] as x}{const G = $derived(log('G', x * m))}<i>{G}</i>{/each}<button onclick={() => { n = n + 1; }}>n</button><button onclick={() => { m = m + 1; }}>m</button><button onclick={() => { n = n + D; m = m + D; }}>nm</button>
