<script>
	const initial = (value) => value;
	let n = $state(initial(2));
	let a = $state(initial('outer'));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<div><em>{#if a}<u>{a}{k}</u>{:else}<s>{a}</s>{/if}</em>{#each xs as x}<i>{x}{a}</i>{/each}<button onclick={() => { a = a - 1; }}>a</button>{#if D}<b>{k}{D}</b>{/if}{let a = $state(log('a', n)), xs = [a, 'y']}{const k = log('k', 'K')}{const D = $derived(log('D', a * 2))}</div><p>{a}</p>
