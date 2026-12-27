<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let xs = $state(initial([1, 2]));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { n = 7; },
		() => { xs = [1, 3]; },
		() => { xs = [1, 3, 0]; },
	];
	let step = 0;
</script>

<section>{#each xs as x}{@const a = log('a' , x !== 1 ? n : 0)}{@const b = log('b', a + x)}<i>{b}{a}</i>{/each}</section>
<button onclick={() => steps[step++]()}>next</button>
