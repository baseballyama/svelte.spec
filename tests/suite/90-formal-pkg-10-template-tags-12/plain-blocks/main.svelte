<script>
	const initial = (value) => value;
	let on = $state(initial(false));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

{let p = log('p', 0), q = log('q', ['a'])}{#if p}<b>yes</b>{:else}<i>no</i>{/if}{#each q as x}<u>{x}</u>{/each}<button onclick={() => { p = p + 1; }}>p</button><button onclick={() => { q = ['b', 'c']; }}>q</button><button onclick={() => { on = !on; }}>on</button>{#if on}<s>{p}{q[1]}</s>{/if}
