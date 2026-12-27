<script>
	const initial = (value) => value;
	let v = $state(initial('v'));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

{v}<div>{v}{const v = log('v', 'in')}{#if v}{v}{w}{let w = $state(log('w', v + 1))}<button onclick={() => { w = w + v; }}>w</button>{#each [1, 2] as v}{const w2 = log('x', w + v)}<i>{w2}{w}</i>{/each}{/if}</div><button onclick={() => { v = 'V'; }}>v</button>
