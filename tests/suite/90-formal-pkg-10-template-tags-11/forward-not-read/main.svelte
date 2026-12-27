<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	const steps = [
		() => { n = 2; },
		() => { n = 3; },
	];
	let step = 0;
</script>

<section>{#if n}{@const a = n === 5 ? b : n}{@const b = n + 1}{@const c = n || b}<p>{a}{b}{c}</p>{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
