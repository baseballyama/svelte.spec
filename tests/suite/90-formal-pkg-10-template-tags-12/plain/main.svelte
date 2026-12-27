<script>
	const initial = (value) => value;
	let seen = $state(initial('-'));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

{let p = 1, s = $state(10)}{const D = $derived(log('D', s + p))}{#if true}<p>{p}</p>{/if}<p>{s}|{D}|{seen}</p><button onclick={() => { p = p + 1; }}>p</button><button onclick={() => { seen = p; }}>see</button><button onclick={() => { s = s + 1; }}>s</button><button onclick={() => { seen = D; }}>D</button>
