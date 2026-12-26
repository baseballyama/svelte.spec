<script>
	import C from './C.svelte';
	let n = $state(0);
	let m = $state(0);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { n = 1; },
		() => { n = 2; y = 21; },
		() => { m = 1; },
		() => { m = 2; },
		() => { m = 0; n = 4; },
		() => { n = 5; x = 11; },
		() => { n = 0; },
	];
	let step = 0;
</script>

<output>{#if check('gt', (n > 5))}<i>first</i>{:else if check('m', (m || (n > 3)))}<b title={m}>{x}</b>{:else}<u>{n}</u><C value={x} {x} {y} />{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
