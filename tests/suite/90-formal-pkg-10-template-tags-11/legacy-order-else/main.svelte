<script>
	const initial = (value) => value;
	let on = initial(true);
	const log = (label, value) => {
		console.log(label);
		return value;
	};
	const steps = [
		() => { on = false; },
		() => { on = true; },
	];
	let step = 0;
</script>

<section>{#if on}{@const x = log('x', 1)}{@const y = log('y', x + 1)}{x}{y}{:else}{@const z = log('z', y + 'z')}{@const x = log('x', 2)}{@const y = log('y', x * 3)}{z}{x}{y}{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
