<script>
	const initial = (value) => value;
	let seen = initial('-');
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

{let p = log('p', 1)}{#if true}<p>{p}</p>{/if}<p>{seen}</p><button onclick={() => { p = p + 1; }}>p</button><button onclick={() => { seen = p; }}>see</button>
