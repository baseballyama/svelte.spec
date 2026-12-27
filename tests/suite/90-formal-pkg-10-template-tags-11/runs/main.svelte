<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let m = $state(initial(1));
	let z = $state(initial(0));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { z = 1; },
		() => { m = 5; },
		() => { n = 2; },
		() => { n = 3; },
		() => { n = 4; },
		() => { m = 6; n = 5; },
		() => { n = 5; },
	];
	let step = 0;
</script>

<section>{#if true}{sum}{big}{@const dbl = log('dbl', n * 2)}{@const big = log('big', dbl !== 2)}{@const { s: sum } = log('sum', { s: big ? m : dbl })}{@const last = log('last', big)}<p>{dbl}{dbl}{big}{sum}{last}{z}</p>{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
