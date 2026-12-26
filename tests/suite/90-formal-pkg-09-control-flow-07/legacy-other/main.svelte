<script>
	import A from './A.svelte';
	import D from './D.svelte';
	let f = () => {};
	let s = 'a';
	let n = NaN;
	let x = 10;
	let y = 20;
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { f = f; },
		() => { s = s; n = n; },
		() => { f = f; x = 11; },
		() => { f = () => 1; },
		() => { n = 0; },
		() => { s = 'b'; y = 21; },
		() => { n = 1; },
	];
	let step = 0;
</script>

<output>{#key check('f', f)}<b>{x}</b><A value={x} {x} {y} />{/key}{#key check('s', (n || s))}<u>{x}</u><D value={s} {s} {x} {y} />{/key}{#key check('n', (s && n))}<i>{y}</i>{/key}</output>
<button on:click={() => steps[step++]()}>next</button>
